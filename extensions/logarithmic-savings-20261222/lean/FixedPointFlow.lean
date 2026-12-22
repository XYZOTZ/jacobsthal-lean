import SmoothFlow
import FlowOrder
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Existence for both integral equations (1751), proved via an explicit
one-half contraction on pairs of bounded, globally continuous functions.
No external existence or measurability assumption is used. -/
open Real Set MeasureTheory
open scoped BoundedContinuousFunction
namespace JacobsthalQueue.Flow
noncomputable section
abbrev BFun := BoundedContinuousFunction (ℝ × ℝ) ℝ
abbrev BPair := BFun × BFun
def part (u : BPair) (i : Bool) : BFun := if i then u.2 else u.1
def clip (D b : ℝ) := max 1 (min D b)
theorem clip_in {D : ℝ} (hD : 1≤D) (b : ℝ) : clip D b∈Icc 1 D :=
  ⟨le_max_left ..,max_le hD (min_le_left ..)⟩
theorem clip_eq {D b : ℝ} (hb : b∈Icc 1 D) : clip D b=b := by
  simp [clip,min_eq_right hb.2,max_eq_right hb.1]
def liftP (D : ℝ) (u : BPair) (i : Bool) (r b : ℝ) := (part u i (r,b))*(clip D b)^2
theorem lift_cont (D : ℝ) (u : BPair) : PairCont (liftP D u) := by
  intro i
  exact (part u i).continuous.mul
    (show Continuous (fun p : ℝ × ℝ => (clip D p.2)^2) by unfold clip; fun_prop)
def mapped (D : ℝ) (u : BPair) (i : Bool) (p : ℝ × ℝ) :=
  smooth (liftP D u) i p.1 (clip D p.2)/(clip D p.2)^2
theorem mapped_cont (D : ℝ) (u : BPair) (i : Bool) : Continuous (mapped D u i) := by
  have hh : Continuous (fun p : ℝ × ℝ => (p.1,clip D p.2)) := by unfold clip; fun_prop
  exact ((smooth_cont (lift_cont D u) i).comp hh).div
    (show Continuous (fun p : ℝ × ℝ => (clip D p.2)^2) by unfold clip; fun_prop)
    (fun p => pow_ne_zero _ (ne_of_gt (zero_lt_one.trans_le (le_max_left ..))))
theorem part_dist (u v : BPair) (i : Bool) (p : ℝ × ℝ) :
    |part u i p-part v i p| ≤ dist u v := by
  rw [← Real.dist_eq,Prod.dist_eq]
  cases i
  · exact (BoundedContinuousFunction.dist_coe_le_dist p).trans (le_max_left ..)
  · exact (BoundedContinuousFunction.dist_coe_le_dist p).trans (le_max_right ..)
theorem mapped_change {D : ℝ} (hD : 1≤D) (u v : BPair) (i : Bool) (p : ℝ × ℝ) :
    |mapped D u i p-mapped D v i p| ≤ dist u v/2 := by
  have hc := clip_in hD p.2
  have hp : 0<clip D p.2 := zero_lt_one.trans_le hc.1
  have hd : ∀ i r x, x∈Icc 1 D → |liftP D u i r x-liftP D v i r x| ≤ dist u v*x^2 := by
    intro j r x hx
    simp only [liftP,clip_eq hx,← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg x)]
    exact mul_le_mul_of_nonneg_right (part_dist u v j (r,x)) (sq_nonneg x)
  have hh := contraction (liftP D u) (liftP D v) dist_nonneg
    (continuous_section (lift_cont D u) D) (continuous_section (lift_cont D v) D)
    hd i p.1 (clip D p.2) hc
  unfold mapped
  rw [←sub_div,abs_div,abs_of_nonneg (sq_nonneg (clip D p.2)),div_le_iff₀ (sq_pos_of_pos hp),
    extend_step hc.1,extend_step hc.1]
  exact hh

theorem mapped_zero {D : ℝ} (hD : 1≤D) (i : Bool) (p : ℝ × ℝ) :
    |mapped D 0 i p| ≤ 1 := by
  have hc := clip_in hD p.2
  have hp : 0<clip D p.2 := zero_lt_one.trans_le hc.1
  have h : ∀ (x r : ℝ), edge (liftP D 0) i r x=0 := by
    intro x r
    cases i <;> simp [liftP,part,edge]
  unfold mapped
  rw [extend_step hc.1]
  simp only [step,h,zero_div,intervalIntegral.integral_zero,sub_zero,abs_div,abs_one,
    abs_of_nonneg (sq_nonneg (clip D p.2)),div_le_iff₀ (sq_pos_of_pos hp),one_mul]
  nlinarith [hc.1,sq_nonneg (clip D p.2-1)]

def bounded_map {D : ℝ} (hD : 1≤D) (u : BPair) (i : Bool) : BFun :=
  BoundedContinuousFunction.ofNormedAddCommGroup (mapped D u i) (mapped_cont D u i)
    (dist u 0/2+1) (fun p => by
      rw [Real.norm_eq_abs]
      have ht := abs_add_le (mapped D u i p-mapped D 0 i p) (mapped D 0 i p)
      rw [sub_add_cancel] at ht
      linarith [mapped_change hD u 0 i p,mapped_zero hD i p])
def op {D : ℝ} (hD : 1≤D) (u : BPair) : BPair := ⟨bounded_map hD u false,bounded_map hD u true⟩
theorem half_contract {D : ℝ} (hD : 1≤D) : ContractingWith (1/2:NNReal) (op hD) := by
  constructor
  · norm_num
  · apply LipschitzWith.of_dist_le_mul
    intro u v
    have hg (i : Bool) : dist (bounded_map hD u i) (bounded_map hD v i) ≤ dist u v/2 := by
      apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
      intro p
      rw [Real.dist_eq]
      exact mapped_change hD u v i p
    rw [Prod.dist_eq]
    have hn : ((1/2:NNReal):ℝ)*dist u v = dist u v/2 := by norm_num; ring
    rw [hn]
    exact max_le (hg false) (hg true)

theorem exists_flow {D : ℝ} (hD : 1≤D) :
    ∃ F : Pair, PairCont F ∧
      (∃ K : ℝ, 0≤K ∧ ∀ i r b, b∈Icc 1 D → |F i r b| ≤ K) ∧
      (∀ i r b, b∈Icc 1 D → F i r b = step F i r b) ∧
      (∀ b∈Icc 1 D, Monotone (fun r => F false r b) ∧ Antitone (fun r => F true r b)) := by
  let u := (half_contract hD).fixedPoint (op hD)
  have hfix : op hD u = u := (half_contract hD).fixedPoint_isFixedPt
  have hsv (i : Bool) (p : ℝ × ℝ) : part u i p = mapped D u i p := by
    have hh := congrArg (fun z : BPair => part z i p) hfix
    cases i <;> exact hh.symm
  have he (i : Bool) (r b : ℝ) (hb : b∈Icc 1 D) :
      liftP D u i r b = step (liftP D u) i r b := by
    have hpos : 0<b := zero_lt_one.trans_le hb.1
    have hh := hsv i (r,b)
    change part u i (r,b)=smooth (liftP D u) i r (clip D b)/(clip D b)^2 at hh
    rw [clip_eq hb,extend_step hb.1] at hh
    simpa [liftP,clip_eq hb] using (eq_div_iff (pow_ne_zero 2 hpos.ne')).mp hh
  let K := (max ‖u.1‖ ‖u.2‖)*D^2
  have hm : 0≤max ‖u.1‖ ‖u.2‖ := le_trans (norm_nonneg _) (le_max_left ..)
  have hK : 0≤K := mul_nonneg hm (sq_nonneg _)
  have hbound (i : Bool) (r b : ℝ) (hb : b∈Icc 1 D) : |liftP D u i r b| ≤ K := by
    have hpart : |part u i (r,b)| ≤ max ‖u.1‖ ‖u.2‖ := by
      rw [← Real.norm_eq_abs]
      cases i
      · exact (BoundedContinuousFunction.norm_coe_le_norm _ _).trans (le_max_left ..)
      · exact (BoundedContinuousFunction.norm_coe_le_norm _ _).trans (le_max_right ..)
    simp only [liftP,clip_eq hb,abs_mul,abs_of_nonneg (sq_nonneg b)]
    exact mul_le_mul hpart (by nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) (show 0 ≤ D+b by linarith [hb.1])] : b^2≤D^2) (sq_nonneg b) hm
  exact ⟨liftP D u,lift_cont D u,⟨K,hK,hbound⟩,he,
    fun _ hb => order_of_solution _ hK (continuous_section (lift_cont D u) D) he hbound hb⟩
end
end JacobsthalQueue.Flow
