import DotJac20261227.DayLowDefectRoot1912
import DotJac20261227.DayThetaStrong1912
import DotJac20261227.CloudInnerVisited1912
import DotJac20261227.EqCanonical1911InnerWhole

open Filter Finset Real JacobsthalQueue.Cell JacobsthalQueue.FinalBridge226
open scoped Topology BigOperators
namespace DotJac20261227.DayCanonicalActualInnerBound1912
open DotJac20261227.DayLowDefectRoot1912 DotJac20261227.DayInnerLossSum1912
open DotJac20261227.DayInnerGrid170 DotJac20261227.DayInnerStrong1912
open DotJac20261227.DayPathFamilies170 DotJac20261227.DayFirstStop170
open DotJac20261227.DayOuterModel170 DotJac20261227.DayScheduledOuter170
open DotJac20261227.DayCutoffs170 DotJac20261227.DayRootAssembly170
open DotJac20261227.DayInnerRelative170
noncomputable section
open Classical

/-- The second expansion on the real old selected set has uniform raw
loss per old mass O(v^15/D²). Every pointwise and total-mass estimate
is applied to the same actual no-stop tree and the same true count. -/
theorem actual_inner_score_budget {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ J : ℝ,0<J ∧ ∀ᶠ w : ℝ in atTop,
      ∀ (Y : ℕ) (s₀ : Finset ℕ) (A : ℕ→ℤ) (w₀ : ℝ) (e₀ : Bool),
      let v:=log w
      let D:=w^δ
      let U₀:=lower w
      let U:=upper w δ
      let κ:=beta E v (Nat.primesLE ⌊w₀⌋₊)
      let M:=(Y:ℝ)*V w₀
      let R':=log ((Y:ℝ)/(∏ p∈s₀,(p:ℝ)))/v
      let r:=R'+w^(-8:ℝ)
      0<Y → w₀≤U₀ → (∀ p∈s₀,p.Prime ∧ U<(p:ℝ)) →
      sideMin e₀*beta E v (Nat.primesLE ⌊U⌋₊)≤R' → R'≤2*D*v^2 →
      v^6<R' → (9/10:ℝ)*D≤r → (if e₀ then 199/100≤r/D else 99/100≤r/D) →
      (innerScore Y ⌊U₀⌋₊ ⌊U⌋₊ s₀ A M E v κ R' (1/w^10) (innerTag w δ) e₀).2/
        mass M s₀≤J*v^15/D^2 := by
  obtain ⟨Cs,Ch,hCs,hCh,hpoint⟩:=DotJac20261227.CloudInnerVisited1912.actual_inner_pointwise hδ hδ'
  let Cw:ℝ:=4000*exp 1+7
  refine ⟨Cs*Cw+Ch,by dsimp [Cw]; positivity,?_⟩
  filter_upwards [hpoint,DotJac20261227.EqCanonical1911InnerWhole.actual_inner_low_whole hδ hδ',
    DotJac20261227.DayThetaStrong1912.actual_inner_outer_product_le_wsq hδ hδ',
    eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop (1536:ℝ),
    inner_grid_eventually hδ] with w hp hlow htotal hw hv hg
  intro Y s₀ A w₀ e₀
  dsimp only
  intro hY hw₀ hsel hroot hrootUp hR' hrD hratio
  let v:=log w
  let D:=w^δ
  let U₀:=lower w
  let U:=upper w δ
  let κ:=beta E v (Nat.primesLE ⌊w₀⌋₊)
  let M:=(Y:ℝ)*V w₀
  let R':=log ((Y:ℝ)/(∏ p∈s₀,(p:ℝ)))/v
  let low:=Nat.primesLE ⌊U₀⌋₊
  let all:=outer ⌊U₀⌋₊ ⌊U⌋₊
  let l:=innerTag w δ
  let Γ:=1/w^10
  let R₀:=rebase R' Γ l s₀
  let R:=param R₀ Γ l
  let rows:=keep R₀ Γ l
  let H:=visit (fun _ _=>false) rows false all.card s₀ all e₀
  have hM:0<M:=mul_pos (by exact_mod_cast hY) (true_product_pos w₀)
  have hprAll : ∀ p∈all,p.Prime:=fun p hp=>(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hpr : ∀ p∈s₀∪all,p.Prime := by
    intro p hp
    rcases mem_union.mp hp with hs|ha
    · exact (hsel p hs).1
    · exact hprAll p ha
  have hd : Disjoint s₀ all := by
    apply disjoint_left.mpr
    intro p hs ha
    have hUp := (Nat.le_floor_iff' (hprAll p ha).ne_zero).mp (Nat.mem_primesLE.mp (mem_filter.mp ha).1).1
    linarith only [(hsel p hs).2,hUp]
  have hrows : ∀ s Q,rows s Q⊆Q := fun _ _=>filter_subset ..
  have hL := hlow R' e₀ s₀ all.card hR' hrD hratio hd
  have hf : ⌊U₀⌋₊≤⌊U⌋₊ := Nat.floor_mono hg.2.1
  have hT := (relative_total_weight (fun _ _=>false) rows hrows false all.card s₀ all e₀ hd).trans (htotal hf)
  have hP := hp Y s₀ A w₀ e₀ hY hw₀ hsel hroot hrootUp
  exact relative_inner_loss_bound Y M E κ w δ low s₀ all A R rows hrows e₀
    hM hpr hd hw hδ'.le hv Cw Cs Ch hCs.le hCh.le
    hL hT (fun a ha _ => (hP a ha).1) (fun a ha hr => (hP a ha).2 hr)

end
end DotJac20261227.DayCanonicalActualInnerBound1912