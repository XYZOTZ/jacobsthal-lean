import DotJac20261227.DayCanonicalFinalCore177
import DotJac20261227.EqCanonical1911OuterWhole
import DotJac20261227.EqCanonical1916ResidualMissed

open Filter Finset Real JacobsthalQueue.FinalBridge226
open scoped BigOperators Topology
namespace DotJac20261227.DayCanonicalFinalMarked177
open DotJac20261227.DayCanonicalFinalCore177 DotJac20261227.DayCanonicalOuterMass1911
open DotJac20261227.DayCanonicalCriticalActual170 DotJac20261227.DayCanonicalOuterMiss1916
open DotJac20261227.DayLossScale170 DotJac20261227.DaySourceGrid170
open DotJac20261227.DayPathFamilies170 DotJac20261227.DayLossPartition170
open DotJac20261227.EqCanonical1916ResidualMissed
noncomputable section
open Classical

/-- All genuine violating reached states are either short, distinct,
geometrically marked (and need the arithmetic fraction argument),
or among the actual geometric/long/repeated exceptional visits. -/
theorem actual_bad_split (d lam δ α₁ α₂ α₃ z : ℝ) (A : ℕ→ℕ) :
    (∑ t∈genuineBad d lam δ α₁ α₂ α₃ z A,weight t.1)≤
    (∑ t∈markedBad d lam δ α₁ α₂ α₃ z A,weight t.1)+
    (∑ t∈outerResidualMissed (Yd d z) lam z δ α₁ α₂
      (genuineStop d lam δ α₁ α₂ α₃ z A),weight t.1) := by
  let B:=genuineBad d lam δ α₁ α₂ α₃ z A
  let mark := fun t : State=>t.1.card≤⌈100*log (log z)⌉₊ ∧
    Set.InjOn (idx (log z) δ) ↑t.1 ∧
    ¬noShapeMark (Yd d z) lam z δ α₁ α₂ (genuineStop d lam δ α₁ α₂ α₃ z A) t
  let L:=outerResidualMissed (Yd d z) lam z δ α₁ α₂ (genuineStop d lam δ α₁ α₂ α₃ z A)
  have hsub : B.filter (fun t=>¬mark t)⊆L := by
    intro t ht
    obtain ⟨ht,hno⟩:=mem_filter.mp ht
    obtain ⟨hvisited,hsmall,_⟩:=mem_filter.mp ht
    refine mem_filter.mpr ⟨hvisited,hsmall,?_⟩
    by_cases hs : t.1.card≤⌈100*log (log z)⌉₊
    · by_cases hd : Set.InjOn (idx (log z) δ) ↑t.1
      · right; right
        by_contra hm
        exact hno ⟨hs,hd,hm⟩
      · exact Or.inr (Or.inl hd)
    · exact Or.inl hs
  calc
    _ = (∑ t∈B.filter mark,weight t.1)+(∑ t∈B.filter (fun t=>¬mark t),weight t.1) := by
      rw [sum_filter_add_sum_filter_not]
    _ ≤ _ := add_le_add_right (sum_le_sum_of_subset_of_nonneg hsub (fun t _ _=>weight_nonneg t.1)) _

/-- The actual geometric missed-window bound, all long and repeated
paths, actual stop positivity, actual low-radius mass, and actual
high-radius loss are now discharged. The unresolved hypotheses are
the exact marked deviation family estimate and, separately, the
uniform real low-radius pointwise defect estimate. -/
theorem h_of_marked_and_pointwise {c d lam δ α₁ α₂ α₃ J : ℝ}
    (hc : 0<c) (hcd : c<d) (hdl : d<lam) (hδ : 0<δ)
    (hδ1 : δ<α₁) (h12 : α₁<α₂) (h23 : α₂<α₃) (h3 : α₃<1)
    (hJ : 0≤J)
    {qMark:ℝ→ℝ} (hq0 : ∀ᶠ z : ℝ in atTop,0≤qMark z)
    (hq : Tendsto (fun z=>qMark z*(log (log z))^14) atTop (𝓝 0))
    (hmarked : ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
      (∑ t∈markedBad d lam δ α₁ α₂ α₃ z A,weight t.1)≤
        qMark z*((log z)^δ)^2/(rootWindow z)^2)
    (hmax : ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
      ∀ t∈genuineLow d lam δ α₁ α₂ α₃ z A,
      genuineDefect d lam δ z A t≤J*(log (log z))^15/((log z)^δ)^2) :
    ∀ᶠ k : ℕ in atTop,(JacobsthalResearch.h k : ℝ)≤JacobsthalQueue.squareScale c k := by
  let al:=δ+(α₁-δ)/3
  let bl:=δ+2*(α₁-δ)/3
  have hδal : δ<al := by dsimp [al]; linarith
  have halb : al<bl := by dsimp [al,bl]; linarith
  have hba : bl<α₁ := by dsimp [bl]; linarith
  have hd : 0<d:=hc.trans hcd
  have hδ' : δ<1 := hδ1.trans (h12.trans (h23.trans h3))
  obtain ⟨qMiss,hqM0,hqM,hmiss⟩ := actual_residual_miss_weight (lam:=lam) (δ:=δ)
    (al:=al) (bl:=bl) (a:=α₁) (b:=α₂) (c:=α₃) hd hδ hδal halb hba h12 h23 h3
  let q:=fun z=>qMark z+qMiss z
  have hqQ0 : ∀ᶠ z : ℝ in atTop,0≤q z := by
    filter_upwards [hq0,hqM0] with z hm hs
    exact add_nonneg hm hs
  have hqQ : Tendsto (fun z=>q z*(log (log z))^14) atTop (𝓝 0) := by
    simpa only [q,add_mul,add_zero] using hq.add hqM
  let C:ℝ:=3240*exp 1+7
  apply h_of_actual_three_budgets hc hcd hdl hδ hδ' hδ1 h12.le h23
    (show 0≤C by dsimp [C]; positivity) hJ hqQ0 hqQ
  · have h := DotJac20261227.EqCanonical1911OuterWhole.actual_outer_low_whole (lam:=lam) hd hδ hδ'
    filter_upwards [h] with z hz
    intro A
    exact hz (genuineStop d lam δ α₁ α₂ α₃ z A)
  · filter_upwards [hmarked,hmiss] with z hm hs
    intro A
    have hb := actual_bad_split d lam δ α₁ α₂ α₃ z A
    refine hb.trans ?_
    have hh := add_le_add (hm A) (hs (genuineStop d lam δ α₁ α₂ α₃ z A))
    exact hh.trans_eq (by dsimp [q];ring)
  · exact hmax

end
end DotJac20261227.DayCanonicalFinalMarked177