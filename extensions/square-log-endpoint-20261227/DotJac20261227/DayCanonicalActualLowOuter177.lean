import DotJac20261227.DayCanonicalActualInnerBound1912
import DotJac20261227.DayInnerRootScale1912
import DotJac20261227.DayCanonicalFinalCore177
import DotJac20261227.DayCanonicalActualOuterLow1912

open Filter Finset Real JacobsthalQueue.Cell JacobsthalQueue.FinalBridge226
open scoped Topology BigOperators
namespace DotJac20261227.DayCanonicalActualLowOuter177
open DotJac20261227.DayCanonicalFinalCore177 DotJac20261227.DayCanonicalCriticalActual170
open DotJac20261227.DayCanonicalOuterMass1911 DotJac20261227.DayInnerRootScale1912
open DotJac20261227.DayCanonicalActualInnerBound1912 DotJac20261227.DayLowDefectRoot1912
open DotJac20261227.DaySourceGrid170 DotJac20261227.DayInnerGrid170
open DotJac20261227.DayInnerStrong1912 DotJac20261227.DayInnerShift1912
open DotJac20261227.DayGenuineRoot170 DotJac20261227.DayLossScale170
open DotJac20261227.DayRootAssembly170 DotJac20261227.DayOuterModel170
open DotJac20261227.DayPathFamilies170 DotJac20261227.DayFirstStop170
open DotJac20261227.DayScheduledOuter170 DotJac20261227.DayCutoffs170
open DotJac20261227.DayLossPartition170 DotJac20261227.Eq1906PinnedWeights
open OAI.Erdos970.NumberTheoryLean DerivativeWeights
noncomputable section
open Classical

/-- The actual second inequality in (1897) at every reached outer
low-radius node, including arbitrarily long/repeated-cell paths.
All inner and outer fields are canonical, on the same original
integer interval and arbitrary residue configuration. -/
theorem actual_low_outer_defect {d lam δ : ℝ} (hd : 0<d) (hlam : 0<lam)
    (hδ : 0<δ) (hδ' : δ<1) :
    ∃ J : ℝ,0<J ∧ ∀ᶠ z : ℝ in atTop,∀ (stop : Stop) (A : ℕ→ℕ),
      ∀ t∈outerH (Yd d z) lam z δ stop,
      outerR (Yd d z) lam z δ t≤(log z)^δ*(log (log z))^2 →
      genuineDefect d lam δ z A t≤J*(log (log z))^15/((log z)^δ)^2 := by
  obtain ⟨Ji,hJi,hi⟩ := actual_inner_score_budget hδ hδ'
  let J:=Ji+16*upperWeight*(lam+1)
  have hJ : 0<J := by
    dsimp [J]
    nlinarith only [hJi,mul_nonneg upperWeight_nonneg (show 0≤lam+1 by linarith)]
  refine ⟨J,hJ,?_⟩
  filter_upwards [tendsto_log_atTop.eventually hi,
    eventual_inner_scales hδ,tendsto_log_atTop.eventually (actual_inner_cells hδ),
    tendsto_log_atTop.eventually (actual_beta_U_lower hδ),
    DotJac20261227.DayCanonicalActualOuterLow1912.actual_outer_low_fields hd hδ hδ' hlam,
    tendsto_log_atTop.eventually_gt_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (1:ℝ)] with z hi hs hc hb hf hw hv
  intro stop A t ht hlow
  let w:=log z
  let v:=log w
  let D:=w^δ
  let K:=D*v^2
  let Y:=Yd d z
  let w₀:=retained z
  let U₀:=lower w
  let U:=DaySourceGrid170.cutoff w δ
  let R':=log ((Y:ℝ)/(∏ p∈t.1,(p:ℝ)))/v
  let R:=param (initial Y lam z) (1/w^10) (tag w δ)
  let κ:=endpointBeta z w₀
  let M:=(Y:ℝ)*V w₀
  let l:=innerTag w δ
  let all:=outer ⌊U₀⌋₊ ⌊U⌋₊
  obtain ⟨hk0,hk2,hw₀,hU,hfloor⟩ := hs
  change U=upper w δ at hU
  obtain ⟨hY,hsel,hRdom,hR'dom,hR'up,hR'lo,hrD,hratio,hgap⟩ := hf stop t ht hlow
  have hM : 0<M:=mul_pos (by exact_mod_cast hY) (true_product_pos w₀)
  have hpr : ∀ p∈all,p.Prime:=fun p hp=>(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hdis : Disjoint t.1 all := by
    apply disjoint_left.mpr
    intro p hs ha
    have hUp := (Nat.le_floor_iff' (hpr p ha).ne_zero).mp (Nat.mem_primesLE.mp (mem_filter.mp ha).1).1
    linarith only [(hsel p hs).2,hUp]
  have hD : 0<D:=rpow_pos_of_pos (zero_lt_one.trans hw) _
  have hβ : D/2≤beta E v (Nat.primesLE ⌊U⌋₊) := by
    rw [hU]
    exact hb
  have hβ0 : 0<beta E v (Nat.primesLE ⌊U⌋₊) := by linarith
  have hband (x : ℝ) (hx : sideMin t.2.2*beta E v (Nat.primesLE ⌊U⌋₊)≤x) :
      DayInnerShift1912.cutoff t.2.2≤x/beta E v (Nat.primesLE ⌊U⌋₊) := by
    apply (le_div_iff₀ hβ0).mpr
    exact hx
  change R'≤2*K at hR'up
  have hR'up' : R'≤2*D*v^2 := by
    simpa only [mul_assoc,K] using hR'up
  have hsel' : ∀ p∈t.1,p.Prime ∧ upper w δ<(p:ℝ) := by
    rw [←hU]
    exact hsel
  have hR'dom' : sideMin t.2.2*beta E v (Nat.primesLE ⌊upper w δ⌋₊)≤R' := by
    rw [←hU]
    exact hR'dom
  have hratio' : if t.2.2 then (199/100:ℝ)≤(R'+w^(-8:ℝ))/D else (99/100:ℝ)≤(R'+w^(-8:ℝ))/D := by
    cases he : t.2.2 <;> simpa [sideMin,he] using hratio
  have hinner := hi Y t.1 (fun p=>(A p:ℤ)) w₀ t.2.2 hY hw₀ hsel' hR'dom'
    hR'up' hR'lo hrD hratio'
  have hinner' : (innerScore Y ⌊U₀⌋₊ ⌊U⌋₊ t.1 (fun p=>(A p:ℤ)) M E v κ R' (1/w^10) l t.2.2).2/
      mass M t.1≤Ji*v^15/D^2 := by
    rw [hU]
    exact hinner
  have hcells : Cells E v (1/w^10) l (Nat.primesLE ⌊U₀⌋₊) all := by
    dsimp [all]
    rw [hU]
    exact hc.2
  exact outer_defect_from_inner_budget Y ⌊U₀⌋₊ ⌊U⌋₊ t.1 t.2.1 (fun p=>(A p:ℤ))
    M E v κ R' (1/w^10) D (lam+1) Ji l t.2.2 R hfloor hM E_pos hv hk0.le hk2 hD
    (fun p hp=>(hsel p hp).1) hdis hβ (hband _ hRdom) (hband _ hR'dom) hgap hcells hinner'

end
end DotJac20261227.DayCanonicalActualLowOuter177