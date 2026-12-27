import DotJac20261227.EqCanonical1911OuterWhole
import DotJac20261227.DayCanonicalOuterMiss1916
import DotJac20261227.Eq1916MissLimit

namespace DotJac20261227.EqCanonical1916ResidualMissed
open Filter Set Finset Real JacobsthalQueue.FinalBridge226
open scoped BigOperators Topology
open DotJac20261227.DayCanonicalOuterMass1911 DotJac20261227.DayCanonicalOuterMiss1916
open DotJac20261227.DayPathFamilies170 DotJac20261227.DayFirstStop170
open DotJac20261227.DayCanonicalCriticalActual170 DotJac20261227.DayGenuineRoot170
open DotJac20261227.DayLossScale170 DotJac20261227.DaySourceGrid170
open DotJac20261227.DayCutoffs170 DotJac20261227.DayScheduledOuter170
open DotJac20261227.Eq1909ActualResiduals DotJac20261227.EqCanonical1911OuterWhole
noncomputable section
open Classical

/-- The exact portion of the actual low family covered by long paths,
repeated cells, or absence of the geometric marked shape. Qualified
rational-record failures despite a shape are deliberately not included. -/
def outerResidualMissed (Y:ℕ) (lam z δ a b:ℝ) (stop:Stop):Finset State:=
  (outerH Y lam z δ stop).filter (fun t=>
    outerR Y lam z δ t≤(log z)^δ*(log (log z))^2 ∧
    (¬(t.1.card≤⌈100*log (log z)⌉₊) ∨
      ¬Set.InjOn (idx (log z) δ) ↑t.1 ∨ noShapeMark Y lam z δ a b stop t))

/-- The pure exceptional weights are small even after normalizing by the
true (D/B)^2 factor: explicitly 7 w^-15. No log losses are hidden. -/
theorem residual_scaled_absorption {w δ:ℝ} (hw:1<w) (hv1:1≤Real.log w) (hδ:0<δ):
    w^(-100:ℝ)+6*w^(-17:ℝ)≤(w^δ/(w/Real.log w))^2*(7*w^(-15:ℝ)) := by
  have hw0:=zero_lt_one.trans hw
  have hB:0<w/Real.log w:=div_pos hw0 (Real.log_pos hw)
  have hBw:w/Real.log w≤w:=div_le_self hw0.le hv1
  have hD:1≤w^δ:=Real.one_le_rpow hw.le hδ.le
  have hratio:w^(-2:ℝ)≤(w^δ/(w/Real.log w))^2:=by
    calc
      _ = 1/w^2 := by rw [Real.rpow_neg hw0.le,show w^(2:ℝ)=w^(2:ℕ) from Real.rpow_natCast w 2,one_div]
      _ ≤ 1/(w/Real.log w)^2:=one_div_le_one_div_of_le (sq_pos_of_pos hB) (pow_le_pow_left₀ hB.le hBw 2)
      _ ≤ (w^δ)^2/(w/Real.log w)^2:=div_le_div_of_nonneg_right (one_le_pow₀ hD) (sq_nonneg _)
      _ = _ := (div_pow ..).symm
  calc
    _ ≤ w^(-17:ℝ)+6*w^(-17:ℝ):=add_le_add
      (Real.rpow_le_rpow_of_exponent_le hw.le (by norm_num)) le_rfl
    _ = w^(-2:ℝ)*(7*w^(-15:ℝ)):=by
      rw [show w^(-2:ℝ)*(7*w^(-15:ℝ))=7*(w^(-2:ℝ)*w^(-15:ℝ)) by ring,←Real.rpow_add hw0]
      norm_num
      ring
    _ ≤ _:=mul_le_mul_of_nonneg_right hratio (by positivity)

/-- A q supplied only for the proven no-shape, long and repeated residuals,
with the actual Mertens log^14 requirement discharged. This does not
supply a bound for all non-stopped bad-defect nodes. -/
theorem actual_residual_miss_weight {d lam δ al bl a b c:ℝ}
    (hd:0<d) (hδ:0<δ) (hδal:δ<al) (halb:al<bl)
    (hba:bl<a) (hab:a<b) (hbc:b<c) (hc:c<1):
    ∃ q:ℝ→ℝ,(∀ᶠ z:ℝ in atTop,0≤q z) ∧
      Tendsto (fun z:ℝ=>q z*(log (log z))^14) atTop (𝓝 0) ∧
      ∀ᶠ z:ℝ in atTop,∀stop:Stop,
        (∑t∈outerResidualMissed (Yd d z) lam z δ a b stop,weight t.1)≤
          q z*((log z)^δ)^2/(rootWindow z)^2 := by
  have hδ1:δ<1:=hδal.trans (halb.trans (hba.trans (hab.trans (hbc.trans hc))))
  obtain ⟨ε,hε,hmiss⟩:=actual_missed_weight (lam:=lam) hd hδ hδal halb hba hab hbc hc
  let q:=fun z:ℝ=>(log z)^(-ε)+7*(log z)^(-15:ℝ)
  have hq0:∀ᶠ z:ℝ in atTop,0≤q z:=by
    filter_upwards [tendsto_log_atTop.eventually_gt_atTop (0:ℝ)] with z hz
    dsimp [q]
    positivity
  have hlim:Tendsto (fun z:ℝ=>q z*(log (log z))^14) atTop (𝓝 0):=by
    have h₁:=Eq1916MissLimit.source_miss_log14 hε
    have h₂: Tendsto (fun z:ℝ=>(log z)^(-(15:ℝ))*(log (log z))^14) atTop (𝓝 0):=
      Eq1916MissLimit.source_miss_log14 (by norm_num : 0<(15:ℝ))
    have hh:=h₁.add (h₂.const_mul 7)
    simp only [mul_zero,add_zero] at hh
    convert hh using 1
    ext z
    dsimp [q]
    ring
  refine ⟨q,hq0,hlim,?_⟩
  filter_upwards [hmiss,tendsto_log_atTop.eventually (outer_visit_residuals hδ hδ1),
    tendsto_log_atTop.eventually_gt_atTop (1:ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (1:ℝ),
    eventually_gt_atTop (1:ℝ)] with z hm hres hw hv1 hz
  intro stop
  let w:=log z
  let v:=log w
  let D:=w^δ
  let B:=rootWindow z
  let Y:=Yd d z
  let H:=outerH Y lam z δ stop
  let all:=outer ⌊cutoff w δ⌋₊ ⌊z⌋₊
  let rows:=keep (initial Y lam z) (1/w^10) (tag w δ)
  let short:=fun t:State=>t.1.card≤⌈100*v⌉₊
  let distinct:=fun t:State=>Set.InjOn (idx w δ) ↑t.1
  let low:=fun t:State=>outerR Y lam z δ t≤D*v^2
  let residual:=fun t:State=>low t∧(¬short t∨¬distinct t∨noShapeMark Y lam z δ a b stop t)
  let G:=H.filter (fun t=>short t∧distinct t∧residual t)
  have hQ:outerPool w δ=all:=by
    unfold outerPool
    simp only [w,all,exp_log (zero_lt_one.trans hz)]
  have hh:=hres stop rows (fun _ _=>filter_subset ..) false all.card true
  change (∑x∈(visit stop rows false all.card ∅ (outerPool w δ) true).filter
    (fun x=>⌈100*log w⌉₊<x.1.card),weight x.1)≤w^(-100:ℝ) ∧
    (∑x∈(visit stop rows false all.card ∅ (outerPool w δ) true).filter
      (fun x=>¬Set.InjOn (idx w δ) ↑x.1),weight x.1)≤6*w^(-17:ℝ) at hh
  rw [hQ] at hh
  have hlong:(∑t∈H.filter (fun t=>¬short t),weight t.1)≤w^(-100:ℝ):=by
    simpa only [short,v,H,outerH,w,not_le] using hh.1
  have hrepeat:(∑t∈H.filter (fun t=>¬distinct t),weight t.1)≤6*w^(-17:ℝ):=hh.2
  have hGsub:G⊆missedShort Y lam z δ a b stop:=by
    intro t ht
    obtain ⟨hH,hs,hdist,hlo,hbad⟩:=mem_filter.mp ht
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨hH,hs,hdist,hlo⟩,?_⟩
    rcases hbad with hp|hp|hp
    · exact (hp hs).elim
    · exact (hp hdist).elim
    · exact hp
  have hG:(∑t∈G,weight t.1)≤(D/B)^2*w^(-ε:ℝ):=
    (sum_le_sum_of_subset_of_nonneg hGsub (fun t _ _=>DayLossPartition170.weight_nonneg _)).trans (hm stop)
  have hp:=three_part_weight H (fun t=>weight t.1) short distinct residual
    (fun t _=>DayLossPartition170.weight_nonneg _)
  have habs:=residual_scaled_absorption hw hv1 hδ
  change (∑t∈H.filter residual,weight t.1)≤q z*D^2/B^2
  calc
    _ ≤ (D/B)^2*w^(-ε:ℝ)+w^(-100:ℝ)+6*w^(-17:ℝ) := by
      have hn:=hp.trans (show _≤(D/B)^2*w^(-ε:ℝ)+w^(-100:ℝ)+6*w^(-17:ℝ) from by
        apply add_le_add
        · apply add_le_add
          · convert hG using 2; ext t; simp [G]
          · convert hlong using 2; ext t; simp only [mem_filter]
        · convert hrepeat using 2; ext t; simp only [mem_filter])
      convert hn using 2
      ext t
      simp only [mem_filter]
    _ ≤ (D/B)^2*w^(-ε:ℝ)+(D/B)^2*(7*w^(-15:ℝ)) := by
      change w^(-100:ℝ)+6*w^(-17:ℝ)≤(D/B)^2*(7*w^(-15:ℝ)) at habs
      rw [add_assoc]
      exact add_le_add le_rfl habs
    _ = _ := by
      change (D/B)^2*w^(-ε:ℝ)+(D/B)^2*(7*w^(-15:ℝ))=(w^(-ε)+7*w^(-15:ℝ))*D^2/B^2
      rw [div_pow]
      ring

end
end DotJac20261227.EqCanonical1916ResidualMissed
