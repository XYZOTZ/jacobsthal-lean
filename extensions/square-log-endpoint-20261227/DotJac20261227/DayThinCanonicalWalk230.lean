import DotJac20261227.DayThinTestingLeaves230
import DotJac20261227.DayCanonicalActualRetention230

namespace DotJac20261227.DayThinCanonicalWalk230
open Finset Real
open scoped BigOperators
noncomputable section

/-- Both independently named, duplicate-free Walk declarations have
literally the same source constructors. This explicit isomorphism
prevents treating merely analogous proof-state predicates as identical. -/
theorem walk_iff {P:Finset ℕ} {β c:ℕ→ℝ} {R B g A v:ℝ} {h:ℕ} {e₀:Bool}
    {I:List ℕ} {r b C:ℝ} {e:Bool} :
    DotJac20261227.DayThinRetention230.Walk P β c R B g A v h e₀ I r b C e ↔
      DotJac20261227.DayCanonicalRetention230.Walk P β c R B g A v h e₀ I r b C e := by
  constructor
  · intro path
    induction path with
    | root=>exact DotJac20261227.DayCanonicalRetention230.Walk.root
    | @step I r b C e p path hn ht hp hord hkeep ih=>
      exact DotJac20261227.DayCanonicalRetention230.Walk.step ih hn ht hp hord hkeep
  · intro path
    induction path with
    | root=>exact DotJac20261227.DayThinRetention230.Walk.root
    | @step I r b C e p path hn ht hp hord hkeep ih=>
      exact DotJac20261227.DayThinRetention230.Walk.step ih hn ht hp hord hkeep

theorem actual_walk_iff {w δ R lam:ℝ} {e₀:Bool}
    {I:List ℕ} {r b C:ℝ} {e:Bool} :
    DotJac20261227.DayThinActualRetention230.ActualWalk w δ R lam e₀ I r b C e ↔
      DotJac20261227.DayCanonicalActualRetention230.ActualWalk w δ R lam e₀ I r b C e :=
  walk_iff

/-- The entire actual finite truncation family is also the canonical
outer-project testing family, including the mandatory height leaf. -/
theorem canonical_terminalAt_iff {w δ R lam:ℝ} {e₀:Bool} {n:ℕ} {I:List ℕ} :
    I∈DotJac20261227.DayThinTestingLeaves230.terminalAt w δ R lam e₀ n ↔
      I.length=n ∧ ∃(r b C:ℝ) (e:Bool),
        DotJac20261227.DayCanonicalActualRetention230.ActualWalk w δ R lam e₀ I r b C e ∧
        (n=DotJac20261227.DayCanonicalActualRetention230.height w ∨
          (r ≤ 10*log w ∧ C < lam*log w+2*DotJac20261227.DayCanonicalActualRetention230.parameterA w)) := by
  rw [DotJac20261227.DayThinTestingLeaves230.terminalAt_iff]
  simp only [actual_walk_iff]
  rfl

#print axioms walk_iff
#print axioms actual_walk_iff
#print axioms canonical_terminalAt_iff
end
end DotJac20261227.DayThinCanonicalWalk230
