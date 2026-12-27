import DotJac20261227.DayCanonicalFinalMarked177
import DotJac20261227.DayCanonicalActualLowOuter177
import DotJac20261227.DayCanonicalSourceParametersFinal177

open Filter Finset Real
open scoped BigOperators Topology
namespace DotJac20261227.DayCanonicalFinalOnlyMarked177
open DotJac20261227.DayCanonicalFinalCore177 DotJac20261227.DayCanonicalFinalMarked177
open DotJac20261227.DayCanonicalActualLowOuter177 DotJac20261227.DayCanonicalSourceParametersFinal177
open JacobsthalQueue.FinalBridge226
open DotJac20261227.DayPathFamilies170
noncomputable section
open Classical

/-- The precisely remaining arithmetic estimate: actual short distinct
deviating states that still have some geometrically marked prefix, yet
remain in the non-stopped tree of the literal rational-record policy.
The missing part of §176–177.4 is concentrated here. -/
def MarkedBudget (d lam δ α₁ α₂ α₃ : ℝ) : Prop :=
  ∃ q : ℝ→ℝ,(∀ᶠ z : ℝ in atTop,0≤q z) ∧
    Tendsto (fun z=>q z*(log (log z))^14) atTop (𝓝 0) ∧
    ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
      (∑ t∈markedBad d lam δ α₁ α₂ α₃ z A,weight t.1)≤
        q z*((log z)^δ)^2/(DotJac20261227.DayLossScale170.rootWindow z)^2

/-- All remaining non-arithmetic bookkeeping on the actual lower-root
proof is eliminated here. Only MarkedBudget remains; in particular
it is not an assumed pointwise sieve estimate or assumed stopping
positivity. This is conditional, not an unconditional solution. -/
theorem h_of_marked_only {c d lam δ α₁ α₂ α₃:ℝ}
    (hc:0<c) (hcd:c<d) (hdl:d<lam) (hδ:0<δ)
    (hδ1:δ<α₁) (h12:α₁<α₂) (h23:α₂<α₃) (h3:α₃<1)
    (hmarked:MarkedBudget d lam δ α₁ α₂ α₃) :
    ∀ᶠ k : ℕ in atTop,(JacobsthalResearch.h k:ℝ)≤JacobsthalQueue.squareScale c k := by
  have hd : 0<d:=hc.trans hcd
  have hl : 0<lam:=hd.trans hdl
  have hδ' : δ<1:=hδ1.trans (h12.trans (h23.trans h3))
  obtain ⟨q,hq0,hq,hM⟩:=hmarked
  obtain ⟨J,hJ,hmax⟩:=actual_low_outer_defect hd hl hδ hδ'
  apply h_of_marked_and_pointwise hc hcd hdl hδ hδ1 h12 h23 h3 hJ.le hq0 hq hM
  filter_upwards [hmax] with z hz
  intro A t ht
  obtain ⟨ht,hR⟩:=mem_filter.mp ht
  exact hz (genuineStop d lam δ α₁ α₂ α₃ z A) A t ht hR

/-- Exact C* and manuscript scale choices, with only the marked-family
estimate at those legitimate choices left as a common arithmetic
input. The displayed decimal is certified strictly below C*. -/
def RemainingMarkedStatement : Prop :=
  ∀ d lam δ α₁ α₂ α₃ : ℝ,0<d → d<lam → lam<Cstar → 0<δ →
    δ<α₁ → α₁<α₂ → α₂<α₃ → α₃<1 →
    (1/(2*Cstar))*lam<δ-δ^2/2 →
    MarkedBudget d lam δ α₁ α₂ α₃

theorem positive_below_decimal_of_marked (hmarked : RemainingMarkedStatement)
    {c:ℝ} (hc:0<c) (hc':c<1.4994651597155250443) :
    ∀ᶠ k : ℕ in atTop,(JacobsthalResearch.h k:ℝ)≤JacobsthalQueue.squareScale c k := by
  obtain ⟨d,lam,δ,a,b,g,hcd,hdl,hlC,hδ,hδ1,h12,h23,h3,hcost⟩:=
    source_scale_choice hc hc'
  exact h_of_marked_only hc hcd hdl hδ hδ1 h12 h23 h3
    (hmarked d lam δ a b g (hc.trans hcd) hdl hlC hδ hδ1 h12 h23 h3 hcost)

end
end DotJac20261227.DayCanonicalFinalOnlyMarked177