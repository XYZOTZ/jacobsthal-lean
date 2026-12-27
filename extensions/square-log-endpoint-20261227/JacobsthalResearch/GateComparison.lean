import JacobsthalResearch.Gate
import OAI.NumberTheory.Jacobsthal.Primes.ReferenceSourcePrimeSets

open Real Filter OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open FinitePathGeometry PrimeTiltGeometry ReferenceAdmission ReferencePrefixRecurrence
open ReferenceSourcePrimeSets ReferenceProductsBasics
open ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimePrefixMass
open ErdosPrimeInputs.PrimeEndpoints ErdosPrimeInputs.PrimeErrorDecay
open scoped Topology

namespace JacobsthalResearch
noncomputable section
attribute [local instance] Classical.propDecidable

theorem source_prime_sum {w : ℝ} (hw : 1 < w) (x : ℝ) (closed : Bool) :
    (∑ p ∈ sourcePrimes w x closed, (p : ℝ)⁻¹) = harmonicMass w false closed 1 x := by
  have he : sourcePrimes w x closed =
      (Nat.primesLE ⌊w ^ x⌋₊).filter fun p =>
        intervalGuard false closed 1 x (primeExponent w p) := by
    ext p
    rw [sourcePrimes_membership hw, Finset.mem_filter, Nat.mem_primesLE,
        Nat.le_floor_iff (rpow_pos_of_pos (zero_lt_one.trans hw) _).le]
    change p.Prime ∧ 1 < primeExponent w p ∧ capGuard closed x (primeExponent w p) ↔
      ((p : ℝ) ≤ w ^ x ∧ p.Prime) ∧ 1 < primeExponent w p ∧ capGuard closed x (primeExponent w p)
    constructor
    · rintro ⟨hp, h1, h2⟩
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      refine ⟨⟨(exponent_le_iff hw hp0).mp ?_, hp⟩, h1, h2⟩
      change primeExponent w p ≤ x
      cases closed
      · exact le_of_lt h2
      · exact h2
    · exact fun h => ⟨h.1.2, h.2⟩
  rw [he, Finset.sum_filter, harmonicMass]

theorem uniform_source_prime_sum {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℝ in atTop, ∀ x : ℝ, 1 ≤ x → ∀ closed : Bool,
      |(∑ p ∈ sourcePrimes w x closed, (p : ℝ)⁻¹) - log x| ≤ ε := by
  obtain ⟨c, C, w₀, hc, _, hw₀, h⟩ := harmonic_prime_measure
  have hl : Tendsto (fun w => C * decay c w) atTop (𝓝 0) := by
    simpa using (ErdosInversePrimeBin.decay_tendsto_zero hc).const_mul C
  filter_upwards [eventually_ge_atTop w₀, hl.eventually (gt_mem_nhds hε)] with w hw he
  intro x hx closed
  rw [source_prime_sum (hw₀.trans_le hw)]
  have hv := h w hw 1 x (by norm_num) hx false closed
  simp only [log_one, sub_zero, one_mul] at hv
  exact hv.trans (le_of_lt he)

variable [gate : Gate]

class ShortGate [g : Gate] : Prop where
  small : log g.u < 1

theorem sum_gate_bound [ShortGate] :
    ∀ᶠ w : ℝ in atTop, (∑ p ∈ sourcePrimes w gate.u true, (p : ℝ)⁻¹) ≤ 1 := by
  have hl : log gate.u < 1 := ShortGate.small
  filter_upwards [uniform_source_prime_sum (sub_pos.mpr hl)] with w hw
  have h := (abs_le.mp (hw gate.u (by linarith [gate.h₂]) true)).2
  linarith

theorem gate_comparison {w : ℝ} (hw : 1 < w)
    (hm : (∑ p ∈ sourcePrimes w gate.u true, (p : ℝ)⁻¹) ≤ 1)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 1 < primeExponent w p) (r : ℝ) :
    polynomial w P .even r ≤ referencePolynomial w P .even r ∧
      referencePolynomial w P .odd r ≤ polynomial w P .odd r := by
  revert hp r
  refine Finset.strongInductionOn P ?_
  intro P ih hp r
  have hs (p : ℕ) (h : p ∈ P) :
      P.filter (fun q => q < p) ⊂ P := Finset.filter_ssubset.mpr ⟨p, h, lt_irrefl _⟩
  have hc (p : ℕ) (h : p ∈ P) := ih _ (hs p h) (fun q hq => hp q (Finset.mem_filter.mp hq).1)
    (r - primeExponent w p)
  constructor
  · rw [refined_recurrence, reference_polynomial_recurrence]
    apply sub_le_sub_left
    apply Finset.sum_le_sum
    intro p h
    rw [ite_eq_left (by trivial : refinedChild .even r (primeExponent w p)),
        ite_eq_left (by trivial : childAdmitted .even r (primeExponent w p))]
    exact mul_le_mul_of_nonneg_left (hc p h).2 (by positivity)
  · rw [refined_recurrence, reference_polynomial_recurrence]
    apply sub_le_sub_left
    apply Finset.sum_le_sum
    intro p h
    by_cases hh : refinedChild .odd r (primeExponent w p)
    · rw [ite_eq_left hh, ite_eq_left (refined_implies_old _ _ _ hh)]
      exact mul_le_mul_of_nonneg_left (hc p h).1 (by positivity)
    rw [ite_eq_right hh]
    by_cases ho : childAdmitted .odd r (primeExponent w p)
    · rw [ite_eq_left ho]
      apply mul_nonneg (by positivity)
      refine le_trans ?_ (hc p h).1
      have ht := (max_le_iff.mp (show max (2 * primeExponent w p) (primeExponent w p + 2)
        ≤ r - primeExponent w p from ho)).1
      have hx : extraExclusion gate.u (primeExponent w p) (r - primeExponent w p) :=
        ⟨ht, lt_of_not_ge (fun hb => hh (max_le ht hb))⟩
      rw [excluded_polynomial (fun q hq => (hp q (Finset.mem_filter.mp hq).1).2.le) hx]
      apply sub_nonneg.mpr
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => by positivity)) hm
      intro q hq
      obtain ⟨hq, hqp⟩ := Finset.mem_filter.mp hq
      obtain ⟨hprime, h1⟩ := hp q hq
      apply (sourcePrimes_membership hw _ _ _).mpr
      refine ⟨hprime, h1, ?_⟩
      have hq0 : 0 < (q : ℝ) := by exact_mod_cast hprime.pos
      have hle : primeExponent w q ≤ primeExponent w p :=
        div_le_div_of_nonneg_right (log_le_log hq0 (by exact_mod_cast hqp.le)) (log_pos hw).le
      change primeExponent w q ≤ gate.u
      linarith [hx.1, hx.2]
    · rw [ite_eq_right ho]

end
end JacobsthalResearch
