import DotJac20261227.DaySourceGrid170
import DotJac20261227.DayGenuineRoot170
import DotJac20261227.DayCanonicalEndpoint170
import DotJac20261227.DayLogMiss170

open Filter Finset Real JacobsthalQueue.FinalBridge226
open scoped Topology BigOperators
namespace DotJac20261227.DayCanonicalCriticalActual170
open DotJac20261227.DayGenuineRoot170 DotJac20261227.DayRootAssembly170
open DotJac20261227.DayOuterModel170 DotJac20261227.DayScheduledOuter170
open DotJac20261227.DayFirstStop170 DotJac20261227.DayCutoffs170
open DotJac20261227.DaySourceGrid170 DotJac20261227.DayLossScale170 DotJac20261227.DayRoot170
open DotJac20261227.DayCanonicalEndpoint170
noncomputable section

def Yd (d z : ℝ) := JacobsthalQueue.squareLength d z

/-- Literally the original outer path recurrence at one critical length,
with all analytic scales and the numbered bins defined, not existential
arbitrary residues or an abstract tree. -/
def actualScore (d lam δ z : ℝ) (A : ℕ→ℕ) (stop : Stop) : ℝ×ℝ :=
  let w := log z
  let v := log w
  let w₀ := retained z
  let U := cutoff w δ
  let low := Nat.primesLE ⌊U⌋₊
  let all := outer ⌊U⌋₊ ⌊z⌋₊
  let Y := Yd d z
  let M := (Y:ℝ)*V w₀
  let κ := endpointBeta z w₀
  let R₁ := initial Y lam z
  let Γ := 1/w^10
  let l := tag w δ
  let R := param R₁ Γ l
  let r := ref M E v κ low R
  let b := baseRef M E v κ low R
  eval Y low (fun p=>(A p:ℤ)) r b stop (keep R₁ Γ l) all.card ∅ all true

/-- With only the two arithmetic budgets of the actual traversal left open,
there are no additional outer-comparison, grid, root, growth, product or
prime-deletion hypotheses between those budgets and h(k). -/
theorem critical_root_from_actual_tree {d lam δ : ℝ} (hd : 0< d) (hδ : 0< δ) (hδ' : δ<1)
    {L : ℝ→ℝ}
    (hloss : Tendsto (fun z=> L z*(rootWindow z)^2/log (log z)) atTop (𝓝 0))
    (hbudget : ∀ᶠ z : ℝ in atTop, ∀ A : ℕ→ℕ, ∃ stop : Stop,
      0≤(actualScore d lam δ z A stop).1 ∧
      (actualScore d lam δ z A stop).2≤(Yd d z:ℝ)*V (retained z)*L z) :
    CriticalRootInput d lam := by
  refine ⟨fun z=> V (retained z)*L z,normalized_tree_loss hloss,?_⟩
  have hY : Growth (Yd d) := JacobsthalQueue.Canonical226.square_growth hd
  filter_upwards [hbudget,actual_cells_eventually hδ hδ',eventual_root_band hY lam,
      JacobsthalQueue.square_length_bounds hd,eventually_gt_atTop (1:ℝ),
      (tendsto_log_atTop.comp tendsto_log_atTop).eventually_gt_atTop (0:ℝ)] with z hbud hcell hband hYb hz hv
  intro A
  obtain ⟨stop,hs,hl⟩ := hbud A
  have hY' : 0<(Yd d z:ℝ) := lt_of_lt_of_le (by positivity : 0<2*z*√z) hYb.1
  exact genuine_lower (Yd d z) ⌊cutoff (log z) δ⌋₊ lam z (retained z) (1/(log z)^10)
    (tag (log z) δ) stop A (L z) hY' hv hcell.1 hband.1 hband.2 hcell.2 hs hl

theorem h_of_actual_tree_budgets {c d lam δ : ℝ} (hc : 0< c) (hcd : c< d) (hdl : d< lam)
    (hδ : 0< δ) (hδ' : δ<1) {L : ℝ→ℝ}
    (hloss : Tendsto (fun z=> L z*(rootWindow z)^2/log (log z)) atTop (𝓝 0))
    (hbudget : ∀ᶠ z : ℝ in atTop, ∀ A : ℕ→ℕ, ∃ stop : Stop,
      0≤(actualScore d lam δ z A stop).1 ∧
      (actualScore d lam δ z A stop).2≤(Yd d z:ℝ)*V (retained z)*L z) :
    ∀ᶠ k : ℕ in atTop,(JacobsthalResearch.h k : ℝ)≤ JacobsthalQueue.squareScale c k := by
  obtain ⟨loss,h0,hcompare⟩ := critical_root_from_actual_tree (hc.trans hcd) hδ hδ' hloss hbudget
  exact h_of_one_critical_root hc hcd hdl h0 hcompare

end
end DotJac20261227.DayCanonicalCriticalActual170
