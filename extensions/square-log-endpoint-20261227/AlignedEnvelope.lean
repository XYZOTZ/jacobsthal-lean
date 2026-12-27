import FullCancellation
open Real Set MeasureTheory Filter
namespace JacobsthalQueue.Fixed
open Flow
noncomputable section

/-- One and the same envelope controls both the corrected flow and the
reference profiles after EVERY bounded translation occurring in (1756).
The quantifier order is uniform in the moving parameter b. -/
theorem aligned_envelope {Q : Pair} {D K : ℝ} (hD : 1≤D) (hK : 0≤K) (hf : PairCont Q)
    (fixed : ∀ i r x, x∈Icc 1 D → Q i r x=step Q i r x)
    (bounded : ∀ i r x, x∈Icc 1 D → |Q i r x|≤K)
    (ref : Bool→ℝ→ℝ) {H : ℝ} (hH : 0<H)
    (dec : ∀ i s, 1≤s → |ref i s-1| ≤ H*exp (-s)) :
    ∃ p C : ℝ, 0<p ∧ 0<C ∧ ∀ b∈Icc 1 D, ∀ r t : ℝ, 0≤t → r-D≤t →
       (∀ i, |Q i t b-1/b| ≤ C*exp (-p*r)) ∧
       (b≤t → ∀ i, |ref i (t/b)/b-1/b| ≤ C*exp (-p*r)) := by
  obtain ⟨q,B,hq,hB,hQ⟩ := uniform_exp_envelope hD hK hf fixed bounded
  have hD0 := zero_lt_one.trans_le hD
  let p := min q (1/D)
  have hp : 0<p := lt_min hq (by positivity)
  refine ⟨p,(B+H)*exp (p*D),hp,by positivity,?_⟩
  intro b hb r t ht hrt
  have hb0 := zero_lt_one.trans_le hb.1
  have hshift : exp (-p*t) ≤ exp (p*D)*exp (-p*r) := by
    rw [←exp_add,exp_le_exp]
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hrt)]
  have hq' : -q*t ≤ -p*t := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_left q (1/D))) ht]
  have hrec : p≤1/b := (min_le_right q (1/D)).trans (one_div_le_one_div_of_le hb0 hb.2)
  have href : -(t/b) ≤ -p*t := by
    rw [div_eq_mul_inv]; rw [one_div] at hrec
    nlinarith [mul_nonneg (sub_nonneg.mpr hrec) ht]
  constructor
  · intro i
    calc
      _ ≤ B*exp (-q*t) := hQ b hb i t
      _ ≤ (B+H)*(exp (p*D)*exp (-p*r)) := mul_le_mul (by linarith) ((exp_le_exp.mpr hq').trans hshift)
          (exp_pos _).le (by linarith)
      _ = _ := by ring
  · intro hbt i
    rw [←sub_div,abs_div,abs_of_pos hb0]
    calc
      _ ≤ |ref i (t/b)-1| := div_le_self (abs_nonneg _) hb.1
      _ ≤ H*exp (-(t/b)) := dec i _ ((le_div_iff₀ hb0).mpr (by simpa using hbt))
      _ ≤ (B+H)*(exp (p*D)*exp (-p*r)) := mul_le_mul (by linarith) ((exp_le_exp.mpr href).trans hshift)
        (exp_pos _).le (by linarith)
      _ = _ := by ring
end
end JacobsthalQueue.Fixed