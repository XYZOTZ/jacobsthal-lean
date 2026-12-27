import DotJac20261227.DayInnerGrid170
import DotJac20261227.DayInnerStrong1912
import DotJac20261227.DayInnerRelTracking1912
import DotJac20261227.DayInnerDefect1912
import DotJac20261227.DayInnerRelative170

open Finset Real Filter JacobsthalQueue.Cell JacobsthalQueue.FinalBridge226
open scoped BigOperators Topology
namespace DotJac20261227.CloudInnerVisited1912
open DotJac20261227.DayInnerGrid170 DotJac20261227.DayInnerStrong1912
open DotJac20261227.DayInnerRelTracking1912 DotJac20261227.DayInnerDefect1912
open DotJac20261227.DayInnerBetaTight1912 DotJac20261227.DayCutoffs170
open DotJac20261227.DayPathFamilies170 DotJac20261227.DayFirstStop170
open DotJac20261227.DayScheduledOuter170 DotJac20261227.DayInnerRelative170
open DotJac20261227.DayLossPartition170 DotJac20261227.DayOuterModel170
noncomputable section
open Classical
set_option maxHeartbeats 2000000

/-- True second-grid labels and prime endpoints, obtained from its fixed
numbered subdivisions, not postulated for relative selected sets. -/
theorem actual_inner_labels {δ:ℝ} (hδ:0<δ) :
    ∀ᶠ w:ℝ in atTop,∀ p∈outer ⌊lower w⌋₊ ⌊upper w δ⌋₊,
      p.Prime ∧ lower w<(p:ℝ) ∧ (log w)^4≤ innerTag w δ p ∧
      log w*innerTag w δ p≤log (p:ℝ) ∧
      log (p:ℝ)≤log w*innerTag w δ p+1/w^20 := by
  filter_upwards [inner_grid_eventually hδ,eventually_ge_atTop (2:ℝ),
    tendsto_log_atTop.eventually_gt_atTop (0:ℝ)] with w hg hw hv
  intro p hp
  have hw0:0<w:=by linarith
  obtain ⟨hU,hpr⟩:=Nat.mem_primesLE.mp (mem_filter.mp hp).1
  have hUp:(p:ℝ)≤upper w δ:=(Nat.le_floor_iff' hpr.ne_zero).mp hU
  have hLo:lower w<(p:ℝ):=by
    by_contra! h
    exact (not_le_of_gt (mem_filter.mp hp).2) ((Nat.le_floor_iff' hpr.ne_zero).mpr h)
  have hb:=inner_idx_ok hw0 hg.1 hpr (mem_filter.mp hp).2 hUp
  let i:=innerIdx w δ p
  obtain ⟨hx,_,hwidth,hlabel⟩:=hg.2.2 i hb.1
  have hLabelEq:log w*innerTag w δ p=log (edge w δ i):=by
    change log w*(log (edge w δ i)/log w)=_
    rw [mul_comm,div_mul_cancel₀ _ hv.ne']
  refine ⟨hpr,hLo,hlabel,?_,?_⟩
  · rw [hLabelEq]
    exact log_le_log hx hb.2.1.le
  · rw [hLabelEq]
    have hp0:(0:ℝ)<p:=by exact_mod_cast hpr.pos
    linarith only [log_le_log hp0 hb.2.2,hwidth]

/-- In the actual fixed δ<1 regime the original upper radius 2K is within
the range of the whole-tree unit relative tracking theorem. -/
theorem eventual_inner_root_range {δ:ℝ} (hδ:δ<1) :
    ∀ᶠ w:ℝ in atTop, 2*w^δ*(log w)^2≤3*w := by
  have h:= (isLittleO_log_rpow_rpow_atTop (2:ℝ) (sub_pos.mpr hδ)).bound (show (0:ℝ)<1 by norm_num)
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with w hh hw
  have hw0:0<w:=lt_trans zero_lt_one hw
  have hpow: (log w)^2≤w^(1-δ):=by
    simpa only [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,rpow_natCast,
      Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (log w)),abs_of_pos (rpow_pos_of_pos hw0 _),one_mul] using hh
  have hm:=mul_le_mul_of_nonneg_left hpow (rpow_pos_of_pos hw0 δ).le
  rw [←rpow_add hw0,show δ+(1-δ)=1 by ring,rpow_one] at hm
  linarith only [hm,hw]

/-- Uniform true inner-node pointwise estimates for the original second
tree. It uses the original integer interval and old selected primes,
rebased at the exact real log of the AP length. No miss-length, pointwise
defect, or inner-node domain hypothesis survives. Only root domain and
actual old-prime provenance enter. -/
theorem actual_inner_pointwise {δ:ℝ} (hδ:0<δ) (hδ':δ<1) :
    ∃ CSmall CHigh:ℝ,0<CSmall ∧ 0<CHigh ∧
    ∀ᶠ w:ℝ in atTop,∀ (Y:ℕ) (s₀:Finset ℕ) (A:ℕ→ℤ) (w₀:ℝ) (e₀:Bool),
    let v:=log w
    let U₀:=lower w
    let U:=upper w δ
    let low:=Nat.primesLE ⌊U₀⌋₊
    let all:=outer ⌊U₀⌋₊ ⌊U⌋₊
    let l:=innerTag w δ
    let Γ:=1/w^10
    let R':=log ((Y:ℝ)/(∏ p∈s₀,(p:ℝ)))/v
    let R₀:=R'+∑ p∈s₀,(l p-Γ)
    let R:=param R₀ Γ l
    let rows:=keep R₀ Γ l
    let H:=visit (fun _ _=>false) rows false all.card s₀ all e₀
    let df:=defect Y ((Y:ℝ)*V w₀) E v (beta E v (Nat.primesLE ⌊w₀⌋₊)) low A R
    0<Y → w₀≤U₀ → (∀ p∈s₀,p.Prime ∧ U<(p:ℝ)) →
    sideMin e₀*beta E v (Nat.primesLE ⌊U⌋₊)≤R' → R'≤2*w^δ*v^2 →
    ∀ a∈H, df a≤CSmall ∧ (v^6<R a.1 a.2.1 a.2.2 → df a≤CHigh*exp (-v^2/384)) := by
  obtain ⟨CSmall,u₁,hCSmall,hu₁,hsmall⟩:=actual_small_defect
  obtain ⟨CHigh,hCHigh,hhigh⟩:=actual_inner_high_defect
  refine ⟨CSmall,CHigh,hCSmall,hCHigh,?_⟩
  filter_upwards [hhigh,actual_inner_cells hδ,actual_inner_labels hδ,
    actual_inner_beta_tight,inner_grid_eventually hδ,
    eventually_ge_atTop (max 1000 u₁),
    tendsto_log_atTop.eventually_ge_atTop (4:ℝ),eventual_inner_root_range hδ'] with w hh hc hl hb hg hw hv hrootRange
  intro Y s₀ A w₀ e₀
  dsimp only
  let v:=log w
  let U₀:=lower w
  let U:=upper w δ
  let low:=Nat.primesLE ⌊U₀⌋₊
  let all:=outer ⌊U₀⌋₊ ⌊U⌋₊
  let l:=innerTag w δ
  let Γ:=1/w^10
  let R':=log ((Y:ℝ)/(∏ p∈s₀,(p:ℝ)))/v
  let R₀:=R'+∑ p∈s₀,(l p-Γ)
  let R:=param R₀ Γ l
  let rows:=keep R₀ Γ l
  let stop:Stop:=fun _ _=>false
  let H:=visit stop rows false all.card s₀ all e₀
  let df:=defect Y ((Y:ℝ)*V w₀) E v (beta E v (Nat.primesLE ⌊w₀⌋₊)) low A R
  intro hY hw₀ hOld hDomain hRtop
  change sideMin e₀*beta E v (Nat.primesLE ⌊U⌋₊)≤R' at hDomain
  change R'≤2*w^δ*v^2 at hRtop
  have hw1000:1000≤w:=(le_max_left _ _).trans hw
  have hv1:1≤v:=by change 4≤v at hv;linarith
  have hv0:0<v:=by linarith
  have hw0:0<w:=by linarith
  have hD₀:100≤v^4:=(by norm_num : (100:ℝ)≤4^4).trans (pow_le_pow_left₀ (by norm_num) hv 4)
  have hLower:w≤U₀:=by
    change w≤w^(v^4:ℝ)
    conv_lhs => rw [←rpow_one w]
    exact rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have huLarge:u₁≤U₀:=((le_max_right _ _).trans hw).trans hLower
  have hCover:low∪all=Nat.primesLE ⌊U⌋₊:=cover hc.1
  have hpr:∀ p∈low∪all,p.Prime:=by rw [hCover];exact fun p hp=>(Nat.mem_primesLE.mp hp).2
  have hdis:Disjoint s₀ all:=by
    apply disjoint_left.mpr
    intro p hp hpa
    have hUp:(p:ℝ)≤U:=(Nat.le_floor_iff' (hOld p hp).1.ne_zero).mp (Nat.mem_primesLE.mp (mem_filter.mp hpa).1).1
    exact (not_lt_of_ge hUp) (hOld p hp).2
  have hI:Strong E v R₀ Γ l low all s₀ all e₀:=by
    refine ⟨Or.inl rfl,Subset.rfl,hdis,?_⟩
    rw [hCover]
    have hRoot : param R₀ Γ l s₀ all e₀=R':=by unfold R₀ param;ring
    rw [hRoot]
    exact hDomain
  have hrows:∀ s Q,rows s Q⊆Q:=fun _ _=>filter_subset ..
  intro a ha
  change a∈H at ha
  have hInv:=strong_visit E v R₀ Γ l low all E_pos hv0 hpr hc.2 false all.card s₀ all e₀ hI ha
  have hRad:=visited_radius_lower E v R₀ Γ l low all E_pos hv0 hpr hc.2 false all.card s₀ all e₀ hI ha
  change (99/100:ℝ)*beta E v low≤R a.1 a.2.1 a.2.2 at hRad
  have hβlo:(99/100:ℝ)*v^4≤beta E v low:=hb.1
  have hβpos:0<beta E v low:=by linarith only [hβlo,hD₀]
  have hRpos:0<R a.1 a.2.1 a.2.2:=by linarith only [hRad,hβpos]
  obtain ⟨hsub,hSel,_hQ⟩:=visit_bounds stop rows hrows false all.card s₀ all e₀ ha
  have hRelative:=relative_bounds stop rows hrows false all.card s₀ all e₀ ha
  have hSelpos (p:ℕ)(hp:p∈a.1):p.Prime ∧ U₀<(p:ℝ):=by
    rcases mem_union.mp (hSel hp) with hp|hp
    · exact ⟨(hOld p hp).1,hg.2.1.trans_lt (hOld p hp).2⟩
    · exact ⟨(hl p hp).1,(hl p hp).2.1⟩
  have htrack:=actual_relative_tracking (Y:ℝ) w l s₀ a.1 a.2.1 a.2.2 hsub hw1000 hv1
    (by exact_mod_cast hY) (fun p hp=>(hSelpos p hp).1.pos)
    (fun p hp=> (show 1≤v^4 by linarith).trans (hl p (hRelative hp)).2.2.1)
    (fun p hp=>(hl p (hRelative hp)).2.2.2.1)
    (fun p hp=>(hl p (hRelative hp)).2.2.2.2)
    (hRtop.trans hrootRange) hRpos.le
  change |R a.1 a.2.1 a.2.2-log ((Y:ℝ)/(∏ p∈a.1,(p:ℝ)))/v|≤1 at htrack
  have hlength:(9/10:ℝ)≤log ((Y:ℝ)/(∏ p∈a.1,(p:ℝ)))/log U₀:=by
    have hL:=inner_length_scalar hv0 hD₀
      (by linarith only [mul_le_mul_of_nonneg_left hβlo (by norm_num : (0:ℝ)≤99/100),hRad]) htrack
    have hlU:log U₀=v^4*v:=by change log (w^(v^4:ℝ))=_;rw [log_rpow hw0]
    rwa [hlU]
  have hActivePr:∀ p∈low∪a.2.1,p.Prime:=by
    intro p hp
    apply hpr p
    rcases mem_union.mp hp with hp|hp
    · exact mem_union_left _ hp
    · exact mem_union_right _ (hInv.2.1 hp)
  have hβmono:beta E v low≤beta E v (low∪a.2.1):=beta_mono E_pos hv0 subset_union_left hActivePr
  have hRdom:if a.2.2 then 1<R a.1 a.2.1 a.2.2/beta E v low else 0<R a.1 a.2.1 a.2.2/beta E v low:=by
    cases he:a.2.2
    · simpa only [he,Bool.false_eq_true,ite_false] using div_pos hRpos hβpos
    · simp only [ite_true]
      apply (lt_div_iff₀ hβpos).mpr
      have hStrong:=hInv.2.2.2
      change sideMin a.2.2*beta E v (low∪a.2.1)≤R a.1 a.2.1 a.2.2 at hStrong
      rw [he] at hStrong
      norm_num [sideMin] at hStrong
      nlinarith only [hStrong,hβpos,hβmono]
  have hLo:=hsmall U₀ v w₀ Y a.1 a.2.1 A R a.2.2 huLarge hv0 hw₀ hY hSelpos
    (by simpa only [Nat.cast_prod] using hlength) hRdom
  change df a≤CSmall at hLo
  refine ⟨hLo,?_⟩
  intro hLarge
  have hHi:=hh Y a.1 a.2.1 A w₀ R a.2.2 hY hw₀ hSelpos
    (by simpa only [Nat.cast_prod] using htrack) hLarge
  exact hHi

#print axioms actual_inner_labels
#print axioms eventual_inner_root_range
#print axioms actual_inner_pointwise
end
end DotJac20261227.CloudInnerVisited1912
