import SmoothFlow
import FlowOrder
open Real Set MeasureTheory Filter
open scoped Topology
namespace JacobsthalQueue.Flow
noncomputable section

/-! The b² trick extends to every b^(p+1) weight with exact contraction
factor 1/(p+1); the exponent may be chosen *after* the depth is known. -/
theorem moment (p : ℕ) (F G : Pair) {D M : ℝ} (hM : 0≤M)
    (hf : SectionOK D F) (hg : SectionOK D G)
    (h : ∀ i r x, x∈Icc 1 D → |F i r x-G i r x| ≤ M*x^(p+1))
    (i : Bool) (r b : ℝ) (hb : b∈Icc 1 D) :
    |step F i r b-step G i r b| ≤ (M/((p:ℝ)+1))*b^(p+1) := by
  let f x := edge F i r x/x
  let g x := edge G i r x/x
  let w x := M*x^p
  have hfg : ∀ x ∈ Icc 1 b, |f x-g x| ≤ w x := by
    intro x hx
    have hp : 0<x := zero_lt_one.trans_le hx.1
    have he := edge_lipschitz F G (M := M*x^(p+1)) (by positivity)
      (fun i r => h i r x ⟨hx.1,hx.2.trans hb.2⟩) i r
    dsimp only [f,g,w]
    rw [← sub_div,abs_div, abs_of_pos hp]
    apply (div_le_iff₀ hp).mpr
    simpa [pow_succ,mul_assoc] using he
  have iw : IntervalIntegrable w volume 1 b :=
    (continuous_const.mul (continuous_id.pow p)).intervalIntegrable 1 b
  have ifg := (hf i r b hb).sub (hg i r b hb)
  have igf := (hg i r b hb).sub (hf i r b hb)
  have boundW : (∫ x in 1..b, w x) ≤ (M/((p:ℝ)+1))*b^(p+1) := by
    dsimp only [w]
    rw [intervalIntegral.integral_const_mul,integral_pow]
    simp only [one_pow]
    have hd : 0 < (p:ℝ)+1 := by positivity
    field_simp
    linarith
  have hA := (intervalIntegral.integral_mono_on hb.1 ifg iw
    (fun x hx => (le_abs_self (f x-g x)).trans (hfg x hx))).trans boundW
  have hB := (intervalIntegral.integral_mono_on hb.1 igf iw
    (fun x hx => (le_abs_self (g x-f x)).trans ((abs_sub_comm _ _).le.trans (hfg x hx)))).trans boundW
  rw [intervalIntegral.integral_sub (hf i r b hb) (hg i r b hb)] at hA
  rw [intervalIntegral.integral_sub (hg i r b hb) (hf i r b hb)] at hB
  apply abs_le.mpr
  unfold step
  constructor <;> linarith

def flat : Pair := fun _ _ x => 1/max 1 x
theorem flat_cont : PairCont flat := by
  intro i
  apply continuous_const.div (continuous_const.max continuous_snd)
  intro p; exact ne_of_gt (zero_lt_one.trans_le (le_max_left ..))

theorem flat_step {D r b : ℝ} (hr : 3*D ≤ r) (hb : b∈Icc 1 D) (i : Bool) :
    step flat i r b = flat i r b := by
  have hm (x : ℝ) (hx : x∈uIcc 1 b) : 0<x ∧ 1≤x ∧ 3*x≤r := by
    rw [uIcc_of_le hb.1] at hx
    exact ⟨zero_lt_one.trans_le hx.1,hx.1,by linarith [hx.2,hb.2]⟩
  have he : (∫ x in 1..b,edge flat i r x/x) = ∫ x in 1..b,1/x^2 := by
    apply intervalIntegral.integral_congr
    intro x hx; obtain ⟨hp,h1,h3⟩ := hm x hx
    have hpos : 0≤x⁻¹ := inv_nonneg.mpr hp.le
    cases i <;> simp [edge,flat,h3,max_eq_right h1,max_eq_left hpos] <;> ring
  have hd : ∀ x ∈ uIcc 1 b, HasDerivAt (fun u : ℝ => -u⁻¹) (1/x^2) x := by
    intro x hx; have hp := (hm x hx).1
    convert ((hasDerivAt_id x).inv hp.ne').neg using 1 <;> first | rfl | (simp only [id_eq,Pi.neg_apply,neg_neg]; ring) | ring
  have hi : IntervalIntegrable (fun x : ℝ => 1/x^2) volume 1 b := by
    apply ContinuousOn.intervalIntegrable
    intro x hx; have hp := (hm x hx).1
    fun_prop (disch := positivity)
  unfold step
  rw [he,intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [flat,max_eq_right hb.1]

def freeze (T : ℝ) (F : Pair) (i : Bool) (r b : ℝ) := F i (max T r) b
theorem freeze_cont (T : ℝ) {F : Pair} (hf : PairCont F) : PairCont (freeze T F) := by
  intro i; exact (hf i).comp (show Continuous (fun p : ℝ × ℝ => (max T p.1,p.2)) by fun_prop)
theorem freeze_at {F : Pair} {D T r b : ℝ} (hr : T+D≤r) (hb : b∈Icc 1 D) (i : Bool) :
    step (freeze T F) i r b = step F i r b := by
  unfold step; congr 1; apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hb.1] at hx
  have hxT : T≤r-x+1 := by linarith [hx.2,hb.2]
  cases i <;> simp [edge,freeze,max_eq_right hxT]

theorem deep_tail {F : Pair} {D K : ℝ} (hD : 1≤D) (hK : 0≤K) (hf : PairCont F)
    (fixed : ∀ i r x, x∈Icc 1 D → F i r x=step F i r x)
    (bounded : ∀ i r x, x∈Icc 1 D → |F i r x|≤K)
    (q n : ℕ) (i : Bool) {r b : ℝ} (hr : ((n:ℝ)+3)*D≤r) (hb : b∈Icc 1 D) :
    |F i r b-flat i r b| ≤ ((K+1)*(1/((q:ℝ)+1))^n)*b^(q+1) := by
  induction n generalizing i r b with
  | zero =>
    have hflat : |flat i r b|≤1 := by
      have hp : 0<b := zero_lt_one.trans_le hb.1
      unfold flat; rw [max_eq_right hb.1,abs_of_pos (by positivity : 0 < 1/b)]
      exact (div_le_iff₀ hp).mpr (by simpa using hb.1)
    have h0 := (abs_sub _ _).trans (add_le_add (bounded i r b hb) hflat)
    have h1 := one_le_pow₀ hb.1 (n:=q+1)
    simp only [pow_zero,mul_one]
    exact h0.trans (le_mul_of_one_le_right (by linarith) h1)
  | succ n ih =>
    let T := ((n:ℝ)+3)*D
    have hT : T+D≤r := by dsimp [T]; push_cast at hr; linarith
    have hhigh : 3*D≤r := by
      dsimp [T] at hT
      nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n) (show 0≤D by linarith)]
    let A := (K+1)*(1/((q:ℝ)+1))^n
    have hA : 0≤A := by dsimp [A]; positivity
    have hi : ∀ j u x, x∈Icc 1 D → |freeze T F j u x-flat j u x|≤ A*x^(q+1) :=
      fun j u x hx => ih j (le_max_left T u) hx
    have hc := moment q (freeze T F) flat hA (continuous_section (freeze_cont T hf) D)
      (continuous_section flat_cont D) hi i r b hb
    rw [freeze_at hT hb,flat_step hhigh hb] at hc
    rw [fixed i r b hb]
    simpa [A,pow_succ,div_eq_mul_inv,mul_assoc] using hc

/-- A direct bound of order exp(-n log n + O_D(n)) using the same
integer for the contraction weight exponent and the graph depth. -/
theorem diagonal_tail {F : Pair} {D K : ℝ} (hD : 1≤D) (hK : 0≤K) (hf : PairCont F)
    (fixed : ∀ i r x, x∈Icc 1 D → F i r x=step F i r x)
    (bounded : ∀ i r x, x∈Icc 1 D → |F i r x|≤K)
    (n : ℕ) (i : Bool) {r b : ℝ} (hr : (((n+1:ℕ):ℝ)+3)*D≤r) (hb : b∈Icc 1 D) :
    |F i r b-flat i r b| ≤ (K+1)*(b/((n:ℝ)+1))^(n+1) := by
  have hh := deep_tail hD hK hf fixed bounded n (n+1) i hr hb
  simpa [div_pow,mul_assoc,div_eq_mul_inv,mul_pow,mul_comm,mul_left_comm] using hh
end
end JacobsthalQueue.Flow
