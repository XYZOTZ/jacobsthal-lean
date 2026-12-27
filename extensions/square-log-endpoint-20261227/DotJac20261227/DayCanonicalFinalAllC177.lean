import DotJac20261227.DayCanonicalFinalOnlyMarked177

open Filter Real
namespace DotJac20261227.DayCanonicalFinalAllC177
open DotJac20261227.DayCanonicalFinalOnlyMarked177
noncomputable section

/-- Exact displayed formula for every fixed real coefficient below the
certified decimal, conditional only on the explicitly named actual
marked-deviation family estimate. Nonpositive coefficients follow
from the same positive-case result by monotonicity. -/
theorem below_decimal_of_marked (hmarked : RemainingMarkedStatement)
    {c:ℝ} (hc : c<1.4994651597155250443) :
    ∀ᶠ k : ℕ in atTop,(JacobsthalResearch.h k:ℝ)≤
      (k:ℝ)^2*exp (-c*(log (log (k:ℝ)))^2) := by
  let b:=max c (1/2:ℝ)
  have hb : 0<b := (by norm_num : (0:ℝ)<1/2).trans_le (le_max_right _ _)
  have hb' : b<1.4994651597155250443 := max_lt_iff.mpr ⟨hc,by norm_num⟩
  filter_upwards [positive_below_decimal_of_marked hmarked hb hb'] with k hk
  change (JacobsthalResearch.h k:ℝ)≤(k:ℝ)^2*exp (-b*(log (log (k:ℝ)))^2) at hk
  refine hk.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (sq_nonneg _))
  nlinarith only [mul_nonneg (sub_nonneg.mpr (le_max_left c (1/2:ℝ)))
    (sq_nonneg (log (log (k:ℝ))))]

end
end DotJac20261227.DayCanonicalFinalAllC177