import DotJac20261227.Eq1946ActualSchemeCandidateFive
import DotJac20261227.DayCanonicalFinalAllC177

open Filter Real
namespace DotJac20261227.Eq1946ActualSchemeAllC
open DotJac20261227.Eq1946ActualSchemeCandidateFive
open DotJac20261227.DayCanonicalFinalAllC177

/-- Exact final displayed bound for every fixed real C below the decimal,
conditional solely on the literal candidate coverage in Lemma 233. -/
theorem below_decimal_of_coverage_five (hcover : RemainingCandidateCoverageFive)
    {c:ℝ} (hc:c<1.4994651597155250443) :
    ∀ᶠ k:ℕ in atTop,(JacobsthalResearch.h k:ℝ)≤
      (k:ℝ)^2*exp (-c*(log (log (k:ℝ)))^2) := by
  apply below_decimal_of_marked _ hc
  intro d lam δ α₁ α₂ α₃ hd hdl hlC hδ hδ1 h12 h23 h3 hcost
  exact marked_budget_of_coverage_five hd hδ hδ1 h12 h23 h3
    (hcover d lam δ α₁ α₂ α₃ hd hdl hlC hδ hδ1 h12 h23 h3 hcost)

end DotJac20261227.Eq1946ActualSchemeAllC
