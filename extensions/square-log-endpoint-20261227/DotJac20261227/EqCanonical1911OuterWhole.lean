import DotJac20261227.Eq1909ActualResiduals
import DotJac20261227.DayCanonicalOuterMass1911

namespace DotJac20261227.EqCanonical1911OuterWhole
open Set Finset Filter Real JacobsthalQueue.FinalBridge226
open scoped BigOperators Topology
open DotJac20261227.DayCanonicalOuterMass1911 DotJac20261227.DayPathFamilies170 DotJac20261227.DayCanonicalCriticalActual170
open DotJac20261227.DayFirstStop170 DotJac20261227.DayCutoffs170
open DotJac20261227.DaySourceGrid170 DotJac20261227.DayScheduledOuter170
open DotJac20261227.DayLossScale170 DotJac20261227.DayGenuineRoot170
open DotJac20261227.Eq1909ActualResiduals
noncomputable section
open Classical

/-- Three parts of one finite actual visit family. The long and repeated
pieces may overlap, but this upper bound does not drop any path, nor
require a new disjoint path representation. -/
theorem three_part_weight {ι:Type*} (F:Finset ι) (W:ι→ℝ)
    (short distinct low:ι→Prop) (hnonneg:∀a∈F,0≤W a):
    (∑a∈F.filter low,W a)≤
      (∑a∈F.filter (fun a=>short a ∧ distinct a ∧ low a),W a)+
      (∑a∈F.filter (fun a=>¬short a),W a)+
      ∑a∈F.filter (fun a=>¬distinct a),W a := by
  simp only [Finset.sum_filter,←Finset.sum_add_distrib]
  apply sum_le_sum
  intro a ha
  by_cases hl:low a <;> by_cases hs:short a <;> by_cases hd:distinct a <;>
    simp [hl,hs,hd] <;>
    linarith [hnonneg a ha]

/-- The original exceptional powers w^-100 and 6 w^-17 are already
smaller than seven units of the main outer mass scale, uniformly in w. -/
theorem outer_residual_absorption {w δ:ℝ} (hw:1<w) (hv1:1≤Real.log w) (hδ:0<δ):
    w^(-100:ℝ)+6*w^(-17:ℝ) ≤
      7*(w^δ)^2*(Real.log w)^7/(w/Real.log w)^2 := by
  have hw0:=zero_lt_one.trans hw
  have hv:=Real.log_pos hw
  have hB:0<w/Real.log w:=div_pos hw0 hv
  have hBw:w/Real.log w≤w:=div_le_self hw0.le hv1
  have hD:1≤w^δ:=Real.one_le_rpow hw.le hδ.le
  have hnum:1≤(w^δ)^2*(Real.log w)^7:=one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hD) (one_le_pow₀ hv1)
  have hsmall:w^(-2:ℝ)≤(w^δ)^2*(Real.log w)^7/(w/Real.log w)^2:=by
    calc
      _ = 1/w^2 := by
        rw [Real.rpow_neg hw0.le,show w^(2:ℝ)=w^(2:ℕ) from Real.rpow_natCast w 2,one_div]
      _ ≤ 1/(w/Real.log w)^2:=one_div_le_one_div_of_le (sq_pos_of_pos hB) (pow_le_pow_left₀ hB.le hBw 2)
      _ ≤ _ := div_le_div_of_nonneg_right hnum (sq_nonneg _)
  calc
    _ ≤ w^(-2:ℝ)+6*w^(-2:ℝ) := by
      exact add_le_add (Real.rpow_le_rpow_of_exponent_le hw.le (by norm_num))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw.le (by norm_num)) (by norm_num))
    _ = 7*w^(-2:ℝ) := by ring
    _ ≤ 7*((w^δ)^2*(Real.log w)^7/(w/Real.log w)^2) :=mul_le_mul_of_nonneg_left hsmall (by norm_num)
    _ = _ := by ring

/-- This is the complete actual outer low-R visit weight from (1895):
the good, true short-distinct portion and both genuine exceptional families
are included. Uniform in the actual first-stop policy. -/
theorem actual_outer_low_whole {d lam δ:ℝ} (hd:0<d) (hδ:0<δ) (hδ1:δ<1):
    ∀ᶠ z:ℝ in atTop,∀ stop:Stop,
      (∑a∈(outerH (Yd d z) lam z δ stop).filter
        (fun a=>outerR (Yd d z) lam z δ a≤(log z)^δ*(log (log z))^2),weight a.1)≤
      (3240*exp 1+7)*((log z)^δ)^2*(log (log z))^7/(rootWindow z)^2 := by
  filter_upwards [actual_short_distinct_weight (lam:=lam) hd hδ hδ1,
    tendsto_log_atTop.eventually (outer_visit_residuals hδ hδ1),
    tendsto_log_atTop.eventually_gt_atTop (1:ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (1:ℝ),
    eventually_gt_atTop (1:ℝ)] with z hgood hres hw hv1 hz
  intro stop
  let w:=log z
  let v:=log w
  let D:=w^δ
  let B:=rootWindow z
  let H:=outerH (Yd d z) lam z δ stop
  let all:=outer ⌊cutoff w δ⌋₊ ⌊z⌋₊
  let rows:=keep (initial (Yd d z) lam z) (1/w^10) (tag w δ)
  let short:=fun a:State=>a.1.card≤⌈100*v⌉₊
  let distinct:=fun a:State=>Set.InjOn (idx w δ) ↑a.1
  let low:=fun a:State=>outerR (Yd d z) lam z δ a≤D*v^2
  have hQ:outerPool w δ=all:=by
    unfold outerPool
    simp only [w,all,exp_log (zero_lt_one.trans hz)]
  have hh:=hres stop rows (fun _ _=>filter_subset ..) false all.card true
  change (∑x∈(visit stop rows false all.card ∅ (outerPool w δ) true).filter
    (fun x=>⌈100*log w⌉₊<x.1.card),weight x.1)≤w^(-100:ℝ) ∧
    (∑x∈(visit stop rows false all.card ∅ (outerPool w δ) true).filter
      (fun x=>¬Set.InjOn (idx w δ) ↑x.1),weight x.1)≤6*w^(-17:ℝ) at hh
  rw [hQ] at hh
  have hlong:(∑a∈H.filter (fun a=>¬short a),weight a.1)≤w^(-100:ℝ):=by
    simpa only [short,v,H,outerH,w,not_le] using hh.1
  have hrepeat:(∑a∈H.filter (fun a=>¬distinct a),weight a.1)≤6*w^(-17:ℝ):=hh.2
  have hDpow:w^(2*δ)=(w^δ)^2:=by
    rw [pow_two,←Real.rpow_add (zero_lt_one.trans hw)]
    congr 1
    ring
  have hG:(∑a∈H.filter (fun a=>short a ∧ distinct a ∧ low a),weight a.1)≤
      (3240*exp 1)*D^2*v^7/B^2 := by
    have h:=hgood stop
    change (∑a∈H.filter (fun a=>short a∧distinct a∧low a),weight a.1)≤(3240*exp 1)*w^(2*δ)*v^7/B^2 at h
    rwa [hDpow] at h
  have hR:=outer_residual_absorption hw hv1 hδ
  have hp:=three_part_weight H (fun a=>weight a.1) short distinct low
    (fun a _ => DayLossPartition170.weight_nonneg _)
  change (∑a∈H.filter low,weight a.1)≤(3240*exp 1+7)*D^2*v^7/B^2
  calc
    _ ≤ (3240*exp 1)*D^2*v^7/B^2+w^(-100:ℝ)+6*w^(-17:ℝ) := by
      refine hp.trans ?_
      apply add_le_add
      · apply add_le_add
        · convert hG using 2; ext x; simp only [mem_filter]
        · convert hlong using 2; ext x; simp only [mem_filter]
      · convert hrepeat using 2; ext x; simp only [mem_filter]
    _ ≤ (3240*exp 1)*D^2*v^7/B^2+7*D^2*v^7/B^2 := by
      change w^(-100:ℝ)+6*w^(-17:ℝ)≤7*D^2*v^7/B^2 at hR
      rw [add_assoc]
      exact add_le_add le_rfl hR
    _ = _ := by ring

/-- Literal existence of a nonnegative common constant for the second
SourceBudgets estimate; no condition on A or stop is needed here. -/
theorem actual_outer_low_whole_exists {d lam δ:ℝ} (hd:0<d) (hδ:0<δ) (hδ1:δ<1):
    ∃ C:ℝ,0≤C ∧ ∀ᶠ z:ℝ in atTop,∀stop:Stop,
      (∑a∈(outerH (Yd d z) lam z δ stop).filter
        (fun a=>outerR (Yd d z) lam z δ a≤(log z)^δ*(log (log z))^2),weight a.1)≤
      C*((log z)^δ)^2*(log (log z))^7/(rootWindow z)^2 :=
  ⟨3240*exp 1+7,by positivity,actual_outer_low_whole hd hδ hδ1⟩

end
end DotJac20261227.EqCanonical1911OuterWhole
