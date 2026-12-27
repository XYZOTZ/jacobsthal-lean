import JacobsthalResearch.BoundaryLoss
import OAI.NumberTheory.Jacobsthal.Paths.ReferencePrefixRecurrence

open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open FinitePathGeometry PrimeTiltPrefixes ReferenceAdmission ReferencePruning ReferencePrefixRecurrence
open ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimePrefixMass

namespace JacobsthalResearch
noncomputable section
attribute [local instance] Classical.propDecidable

class Gate where
  u : ℝ
  h₂ : 2 ≤ u
  h₃ : u < 3

variable [gate : Gate]

def height (x : ℝ) : ℝ := max (2 * x) (x + gate.u)

def refinedChild : Side → ℝ → ℝ → Prop
  | .even, _, _ => True
  | .odd, r, x => max (2 * x) (x + gate.u) ≤ r - x

def refinedPath (w : ℝ) : Side → ℝ → List ℕ → Prop
  | _, _, [] => True
  | i, r, p :: ps => refinedChild i r (primeExponent w p) ∧
      refinedPath w i.flip (r - primeExponent w p) ps

theorem refined_append (w r : ℝ) (i : Side) (ps qs : List ℕ) :
    refinedPath w i r (ps ++ qs) ↔ refinedPath w i r ps ∧
      refinedPath w (endSide i ps) (primeFinalGap w r ps) qs := by
  induction ps generalizing i r with
  | nil => simp [refinedPath, primeFinalGap, endSide]
  | cons p ps ih => simp only [List.cons_append, refinedPath, primeFinalGap, endSide, ih, and_assoc]

theorem refined_implies_old (i : Side) (r x : ℝ) (h : refinedChild i r x) :
    childAdmitted i r x := by
  cases i with
  | even => trivial
  | odd =>
    change max (2*x) (x+2) ≤ r-x
    exact (max_le_max le_rfl (add_le_add le_rfl gate.h₂)).trans h

theorem refinedPath_implies_old (w : ℝ) (i : Side) (r : ℝ) (ps : List ℕ)
    (h : refinedPath w i r ps) : admitted w i r ps := by
  induction ps generalizing i r with
  | nil => trivial
  | cons p ps ih => exact ⟨refined_implies_old _ _ _ h.1, ih _ _ h.2⟩

def refinedPrefixes (w : ℝ) (P : Finset ℕ) (i : Side) (r : ℝ) : Finset (List ℕ) :=
  (decreasingPrefixes P).filter (refinedPath w i r)

def polynomial (w : ℝ) (P : Finset ℕ) (i : Side) (r : ℝ) : ℝ :=
  ∑ ps ∈ refinedPrefixes w P i r, (-1 : ℝ) ^ ps.length * prefixWeight ps

-- 将上游 reference_polynomial_recurrence 的按首个素数分组证明用于新门槛。
theorem refined_recurrence (w : ℝ) (P : Finset ℕ) (i : Side) (r : ℝ) :
    polynomial w P i r = 1 -
      ∑ p ∈ P, if refinedChild i r (primeExponent w p) then
        (p : ℝ)⁻¹ * polynomial w (P.filter (fun q => q < p)) i.flip (r - primeExponent w p)
        else 0 := by
  have he (P : Finset ℕ) (i : Side) (r : ℝ) :
      polynomial w P i r = ∑ ps ∈ decreasingPrefixes P,
        if refinedPath w i r ps then signedWeight ps else 0 := by
    rw [polynomial, refinedPrefixes, Finset.sum_filter]
    rfl
  rw [he, sum_decreasing_by_first, ite_eq_left (by trivial : refinedPath w i r []),
      show signedWeight [] = 1 by simp [signedWeight, prefixWeight], sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  by_cases hc : refinedChild i r (primeExponent w p)
  · rw [ite_eq_left hc, he, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro ps _
    simp only [refinedPath, hc, true_and, signedWeight, List.length_cons, pow_succ,
      prefixWeight, List.map_cons, List.prod_cons]
    split_ifs <;> ring
  · simp [refinedPath, hc]

theorem short_odd (w : ℝ) (P : Finset ℕ) (r : ℝ)
    (hp : ∀ p ∈ P, 1 ≤ primeExponent w p) (hr : r < 2 + gate.u) :
    polynomial w P .odd r = 1 := by
  rw [refined_recurrence, Finset.sum_eq_zero, sub_zero]
  intro p h
  exact ite_eq_right (fun he => by
    have := (max_le_iff.mp (show max (2 * primeExponent w p)
      (primeExponent w p + gate.u) ≤ r - primeExponent w p from he)).2
    linarith [hp p h])

/-- 额外排除的下界节点的参考值。这里保留了所有素数端点和离散权重。 -/
theorem excluded_polynomial {w x r : ℝ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, 1 ≤ primeExponent w p) (hx : extraExclusion gate.u x r) :
    polynomial w P .even r = 1 - ∑ p ∈ P, (p : ℝ)⁻¹ := by
  rw [refined_recurrence]
  congr 1
  apply Finset.sum_congr rfl
  intro p h
  rw [ite_eq_left (by trivial : refinedChild .even r (primeExponent w p))]
  change (p : ℝ)⁻¹ * polynomial w _ .odd _ = _
  rw [short_odd w _ _ (fun q hq => hp q (Finset.mem_filter.mp hq).1)
    (by linarith [hp p h, hx.1, hx.2, gate.h₃]), mul_one]

end
end JacobsthalResearch
