import FlowContraction
import Mathlib.Tactic.SplitIfs

/-! §158.1: any bounded integrable solution of the actual integral equations
is monotone in the position parameter (opposite order for the two rows).
The proof contracts the *one-sided order defect*, without assuming that
independently constructed Picard iterates are measurable. -/
open Real Set MeasureTheory Filter
open scoped Topology
namespace JacobsthalQueue.Flow
noncomputable section

def defect (i : Bool) (F : Pair) (r s b : ℝ) :=
  if i then F true s b - F true r b else F false r b - F false s b

theorem max_defect {a b m : ℝ} (hm : 0≤m) (h : a-b≤m) :
    max a 0 - max b 0 ≤ m := by
  rw [sub_le_iff_le_add]
  exact max_le (by linarith [le_max_left b 0]) (by linarith [le_max_right b 0])

theorem oneSided (F : Pair) {D M : ℝ} (hM : 0≤M) (hf : SectionOK D F)
    (h : ∀ i r s x, r≤s → x∈Icc 1 D → defect i F r s x ≤ M*x^2)
    (i : Bool) {r s b : ℝ} (hrs : r≤s) (hb : b∈Icc 1 D) :
    defect i (step F) r s b ≤ (M/2)*b^2 := by
  let w (x : ℝ) := M*x
  have iw : IntervalIntegrable w volume 1 b :=
    (continuous_const.mul continuous_id).intervalIntegrable 1 b
  have hw : (∫ x in 1..b, w x) ≤ M/2*b^2 := by
    dsimp only [w]
    rw [intervalIntegral.integral_const_mul,integral_id]
    nlinarith only [hM]
  have leW {x u v : ℝ} (hx : x∈Icc 1 b) (hh : u-v≤M*x^2) :
      u/x - v/x ≤ w x := by
    rw [← sub_div]
    apply (div_le_iff₀ (zero_lt_one.trans_le hx.1)).mpr
    dsimp only [w]; nlinarith only [hh]
  cases i
  · have hh := (intervalIntegral.integral_mono_on hb.1
      ((hf false s b hb).sub (hf false r b hb)) iw (fun x hx => leW hx
      (h true (r-x+1) (s-x+1) x (by linarith) ⟨hx.1,hx.2.trans hb.2⟩))).trans hw
    rw [intervalIntegral.integral_sub (hf false s b hb) (hf false r b hb)] at hh
    change (1-_) - (1-_) ≤ _; linarith
  · have hdiff (x : ℝ) (hx : x∈Icc 1 b) : edge F true r x-edge F true s x≤M*x^2 := by
      have hmx : 0≤M*x^2 := by positivity
      by_cases hr : 3*x≤r
      · have hs : 3*x≤s := hr.trans hrs
        simpa only [edge,ite_true,hr,hs] using max_defect hmx
          (h false (r-x+1) (s-x+1) x (by linarith) ⟨hx.1,hx.2.trans hb.2⟩)
      · by_cases hs : 3*x≤s
        · simp only [edge,ite_true,hr,hs,ite_false]
          linarith [le_max_right (F false (s-x+1) x) 0]
        · simpa [edge,hr,hs] using hmx
    have hh := (intervalIntegral.integral_mono_on hb.1
      ((hf true r b hb).sub (hf true s b hb)) iw (fun x hx => leW hx (hdiff x hx))).trans hw
    rw [intervalIntegral.integral_sub (hf true r b hb) (hf true s b hb)] at hh
    change (1-_) - (1-_) ≤ _; linarith

theorem order_of_solution (F : Pair) {D K : ℝ} (hK : 0≤K) (hf : SectionOK D F)
    (fixed : ∀ i r x, x∈Icc 1 D → F i r x=step F i r x)
    (hbounded : ∀ i r x, x∈Icc 1 D → |F i r x| ≤ K)
    {b : ℝ} (hb : b∈Icc 1 D) :
    Monotone (fun r => F false r b) ∧ Antitone (fun r => F true r b) := by
  have hn (n : ℕ) : ∀ i r s x, r≤s → x∈Icc 1 D →
      defect i F r s x ≤ ((2*K)*(1/2:ℝ)^n)*x^2 := by
    induction n with
    | zero =>
      intro i r s x _ hx
      have hx1 : 1≤x^2 := by nlinarith [hx.1, sq_nonneg (x-1)]
      have hbig := mul_le_mul_of_nonneg_left hx1 (by positivity : 0≤2*K)
      have hr := abs_le.mp (hbounded i r x hx)
      have hs := abs_le.mp (hbounded i s x hx)
      cases i <;> simp [defect] at * <;> linarith
    | succ n ih =>
      intro i r s x hrs hx
      have hh := oneSided F (M := (2*K)*(1/2:ℝ)^n) (by positivity) hf ih i hrs hx
      have he : defect i F r s x = defect i (step F) r s x := by
        cases i <;> simp only [defect, Bool.false_eq_true, ite_false, ite_true] <;>
          rw [fixed _ r x hx,fixed _ s x hx]
      rw [he]
      convert hh using 1; rw [pow_succ]; ring
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)<1)).const_mul (2*K)).mul_const (b^2)
  rw [mul_zero,zero_mul] at lim
  have hall (i : Bool) {r s : ℝ} (hrs : r≤s) : defect i F r s b ≤ 0 :=
    ge_of_tendsto lim (Eventually.of_forall fun n => hn n i r s b hrs hb)
  exact ⟨fun r s hrs => sub_nonpos.mp (hall false hrs),fun r s hrs => sub_nonpos.mp (hall true hrs)⟩
end
end JacobsthalQueue.Flow
