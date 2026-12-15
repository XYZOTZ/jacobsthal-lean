import OAI.NumberTheory.Jacobsthal.Model

namespace JacobsthalResearch

open Filter OAI.Erdos970.NumberTheoryLean.Targets

/-- 第 149 节推论 203 的式 (1676)。一个常数和一个门槛同时适用于所有模数和起点。 -/
def ImprovedJacobsthal : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ k : ℕ in atTop,
    ∃ m : ℕ, IsJacobsthalBound k m ∧
      (m : ℝ) ≤ D * (k : ℝ) ^ 2 /
        ((Real.log (k : ℝ)) ^ ((3507 / 20000 : ℚ) : ℝ) *
         (Real.log (Real.log (k : ℝ))) ^ 2)

end JacobsthalResearch
