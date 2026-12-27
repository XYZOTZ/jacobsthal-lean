import DotJac20261227.DayCanonicalExactFinal170
import DotJac20261227.DayCanonicalOuterMiss1916
import DotJac20261227.CloudCanonicalStopScore177
import DotJac20261227.CloudCanonicalHighVisitedLoss170

open Filter Finset Real JacobsthalQueue.FinalBridge226
open scoped BigOperators Topology
namespace DotJac20261227.DayCanonicalFinalCore177
open DotJac20261227.DayCanonicalExactFinal170 DotJac20261227.DayCanonicalCriticalActual170
open DotJac20261227.DayCanonicalOuterMass1911 DotJac20261227.DayCanonicalOuterMiss1916
open DotJac20261227.DayStopPolicy177 DotJac20261227.DayGenuineRoot170
open DotJac20261227.DayRootAssembly170 DotJac20261227.DaySourceGrid170
open DotJac20261227.DayOuterModel170 DotJac20261227.DayScheduledOuter170
open DotJac20261227.DayCutoffs170 DotJac20261227.DayPathFamilies170
open DotJac20261227.DayFirstStop170 DotJac20261227.DayLossScale170
open DotJac20261227.DayLossPartition170
noncomputable section
open Classical

def genuineStop (d lam δ α₁ α₂ α₃ z : ℝ) (A : ℕ→ℕ) : Stop :=
  sourceStop (Yd d z) lam z δ α₁ α₂ α₃ (fun p=>(A p:ℤ))

def genuineH (d lam δ α₁ α₂ α₃ z : ℝ) (A : ℕ→ℕ) :=
  outerH (Yd d z) lam z δ (genuineStop d lam δ α₁ α₂ α₃ z A)

def genuineR (d lam δ z : ℝ) (t : State) := outerR (Yd d z) lam z δ t

def genuineDefect (d lam δ z : ℝ) (A : ℕ→ℕ) (t : State) :=
  let Y := Yd d z
  let w := log z
  let v := log w
  let w₀ := retained z
  let R := param (initial Y lam z) (1/w^10) (tag w δ)
  defect Y ((Y:ℝ)*V w₀) E v (endpointBeta z w₀) (Nat.primesLE ⌊cutoff w δ⌋₊)
    (fun p=>(A p:ℤ)) R t

def genuineLow (d lam δ α₁ α₂ α₃ z : ℝ) (A : ℕ→ℕ) :=
  (genuineH d lam δ α₁ α₂ α₃ z A).filter (fun t=>
    genuineR d lam δ z t≤(log z)^δ*(log (log z))^2)

def genuineBad (d lam δ α₁ α₂ α₃ z : ℝ) (A : ℕ→ℕ) :=
  (genuineH d lam δ α₁ α₂ α₃ z A).filter (fun t=>
    genuineR d lam δ z t≤(log z)^δ*(log (log z))^2 ∧
    2/(((log z)^δ)^2*(log (log z))^12)<genuineDefect d lam δ z A t)

/-- The exact still-uncovered marked deviation set of §177.4: these
are reached actual violating states, short and distinct in the true
grid, with at least one geometric marked opportunity. Its bound is
not implied by the geometric missing-window theorem. -/
def markedBad (d lam δ α₁ α₂ α₃ z : ℝ) (A : ℕ→ℕ) :=
  (genuineBad d lam δ α₁ α₂ α₃ z A).filter fun t=>
    t.1.card≤⌈100*log (log z)⌉₊ ∧ Set.InjOn (idx (log z) δ) ↑t.1 ∧
    ¬noShapeMark (Yd d z) lam z δ α₁ α₂ (genuineStop d lam δ α₁ α₂ α₃ z A) t

/-- Actual stop positivity and high-radius total loss no longer appear
as premises. The three remaining estimates here all refer to the
literal source's same reached states, not existential weights. -/
theorem h_of_actual_three_budgets {c d lam δ α₁ α₂ α₃ C J : ℝ}
    (hc : 0<c) (hcd : c<d) (hdl : d<lam) (hδ : 0<δ) (hδ' : δ<1)
    (hδ1 : δ<α₁) (h12 : α₁≤α₂) (h23 : α₂<α₃)
    (hC : 0≤C) (hJ : 0≤J)
    {q : ℝ→ℝ} (hq0 : ∀ᶠ z : ℝ in atTop,0≤q z)
    (hq : Tendsto (fun z=>q z*(log (log z))^14) atTop (𝓝 0))
    (hlo : ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
      (∑ t∈genuineLow d lam δ α₁ α₂ α₃ z A,weight t.1)≤
        C*((log z)^δ)^2*(log (log z))^7/(rootWindow z)^2)
    (hbad : ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
      (∑ t∈genuineBad d lam δ α₁ α₂ α₃ z A,weight t.1)≤
        q z*((log z)^δ)^2/(rootWindow z)^2)
    (hmax : ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
      ∀ t∈genuineLow d lam δ α₁ α₂ α₃ z A,
      genuineDefect d lam δ z A t≤J*(log (log z))^15/((log z)^δ)^2) :
    ∀ᶠ k : ℕ in atTop,(JacobsthalResearch.h k : ℝ)≤JacobsthalQueue.squareScale c k := by
  have hd : 0<d := hc.trans hcd
  apply h_of_source_budgets hc hcd hdl hδ hδ' hC hJ (show (0:ℝ)≤1 by norm_num) hq0 hq
  filter_upwards [DotJac20261227.CloudCanonicalStopScore177.actual_stop_budget (lam:=lam) hd hδ.le hδ1 h12 h23 hδ',
    DotJac20261227.CloudCanonicalHighVisitedLoss170.actual_high_budget (lam:=lam) hd hδ hδ',
    hlo,hbad,hmax] with z hs hi hl hb hm
  intro A
  let stop := genuineStop d lam δ α₁ α₂ α₃ z A
  refine ⟨hs A,hl A,hb A,?_,hi A stop⟩
  intro t ht hR
  exact hm A t (mem_filter.mpr ⟨ht,hR⟩)

end
end DotJac20261227.DayCanonicalFinalCore177