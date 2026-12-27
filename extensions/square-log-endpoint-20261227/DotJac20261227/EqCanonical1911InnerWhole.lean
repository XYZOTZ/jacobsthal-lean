import DotJac20261227.EqCanonical1911OuterWhole
import DotJac20261227.Eq1911InnerVisitedWeight

namespace DotJac20261227.EqCanonical1911InnerWhole
open Set Finset Filter Real
open scoped BigOperators Topology
open DotJac20261227.DayFirstStop170 DotJac20261227.DayPathFamilies170
open DotJac20261227.DayInnerGrid170 DotJac20261227.DayCutoffs170
open DotJac20261227.DayScheduledOuter170 DotJac20261227.Eq1909ActualResiduals
open DotJac20261227.EqCanonical1911OuterWhole DotJac20261227.Eq1911InnerVisitedWeight
noncomputable section
open Classical

/-- Both original inner exceptional powers, absorbed into seven units of
the true (1912) scale. This uses D=w^δ and δ<1, not a new mass premise. -/
theorem inner_residual_absorption {w δ:ℝ} (hw:1<w) (hv1:1≤Real.log w) (hδ1:δ<1):
    w^(-100:ℝ)+6*w^(-17:ℝ) ≤7*(Real.log w)^15/(w^δ)^2 := by
  have hw0:=zero_lt_one.trans hw
  have hD:0<w^δ:=Real.rpow_pos_of_pos hw0 _
  have hDw:w^δ≤w:=by
    calc
      _≤w^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le hw.le hδ1.le
      _=_:=Real.rpow_one w
  have hnum:1≤(Real.log w)^15:=one_le_pow₀ hv1
  have hsmall:w^(-2:ℝ)≤(Real.log w)^15/(w^δ)^2:=by
    calc
      _ = 1/w^2 := by
        rw [Real.rpow_neg hw0.le,show w^(2:ℝ)=w^(2:ℕ) from Real.rpow_natCast w 2,one_div]
      _ ≤ 1/(w^δ)^2:=one_div_le_one_div_of_le (sq_pos_of_pos hD) (pow_le_pow_left₀ hD.le hDw 2)
      _ ≤ _ :=div_le_div_of_nonneg_right hnum (sq_nonneg _)
  calc
    _ ≤ w^(-2:ℝ)+6*w^(-2:ℝ) := by
      exact add_le_add (Real.rpow_le_rpow_of_exponent_le hw.le (by norm_num))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw.le (by norm_num)) (by norm_num))
    _ = 7*w^(-2:ℝ) := by ring
    _ ≤ 7*((Real.log w)^15/(w^δ)^2):=mul_le_mul_of_nonneg_left hsmall (by norm_num)
    _ = _ := by ring

/-- The complete actual (1912) lower-radius visit family. Every genuine
inner visit is included, regardless of length or label repetition. Weight
counts only the relative newly-selected primes; the initial parity,
physical start, grid, stopping policy and recursion are exactly those of
the already verified actual short-distinct theorem. -/
theorem actual_inner_low_whole {δ:ℝ} (hδ:0<δ) (hδ1:δ<1):
    ∀ᶠ w:ℝ in atTop,∀ (R:ℝ) (e₀:Bool) (s₀:Finset ℕ) (fuel:ℕ),
      let v:=Real.log w
      let r:=R+w^(-8:ℝ)
      let D:=w^δ
      let Γ:=1/w^10
      let l:=innerTag w δ
      let R₀:=R+∑p∈s₀,(l p-Γ)
      let all:=outer ⌊lower w⌋₊ ⌊upper w δ⌋₊
      let rows:=keep R₀ Γ l
      let stop:Stop:=fun _ _=>false
      R>v^6 → 9/10*D≤r → (if e₀ then (199/100:ℝ)≤r/D else (99/100:ℝ)≤r/D) →
      Disjoint s₀ all →
      (∑a∈(visit stop rows false fuel s₀ all e₀).filter
        (fun a=>param R₀ Γ l a.1 a.2.1 a.2.2≤v^6),weight (a.1\s₀))≤
      (4000*Real.exp 1+7)*v^15/D^2 := by
  filter_upwards [actual_inner_visit_weight hδ hδ1,inner_visit_residuals hδ hδ1,
    eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ)] with w hgood hres hw hv1
  intro R e₀ s₀ fuel
  dsimp only
  let v:=Real.log w
  let r:=R+w^(-8:ℝ)
  let D:=w^δ
  let Γ:=1/w^10
  let l:=innerTag w δ
  let R₀:=R+∑p∈s₀,(l p-Γ)
  let all:=outer ⌊lower w⌋₊ ⌊upper w δ⌋₊
  let rows:=keep R₀ Γ l
  let stop:Stop:=fun _ _=>false
  let H:=visit stop rows false fuel s₀ all e₀
  let W:=fun a:State=>weight (a.1\s₀)
  let short:=fun a:State=>(a.1\s₀).card≤⌈100*v⌉₊
  let distinct:=fun a:State=>Set.InjOn (innerIdx w δ) ↑(a.1\s₀)
  let low:=fun a:State=>param R₀ Γ l a.1 a.2.1 a.2.2≤v^6
  let G:=H.filter (fun a=>short a∧distinct a∧low a)
  intro hR hDr hratio hd
  have hQ:innerPool w δ=all:=rfl
  have hdis:Disjoint s₀ (innerPool w δ):=hd
  have hh:=hres stop rows (fun _ _=>filter_subset ..) false fuel s₀ e₀ hdis
  change (∑x∈(visit stop rows false fuel s₀ (innerPool w δ) e₀).filter
    (fun x=>⌈100*log w⌉₊<(x.1\s₀).card),weight (x.1\s₀))≤w^(-100:ℝ) ∧
    (∑x∈(visit stop rows false fuel s₀ (innerPool w δ) e₀).filter
      (fun x=>¬Set.InjOn (innerIdx w δ) ↑(x.1\s₀)),weight (x.1\s₀))≤6*w^(-17:ℝ) at hh
  rw [hQ] at hh
  have hlong:(∑a∈H.filter (fun a=>¬short a),W a)≤w^(-100:ℝ):=by
    simpa only [short,v,W,H,not_le] using hh.1
  have hrepeat:(∑a∈H.filter (fun a=>¬distinct a),W a)≤6*w^(-17:ℝ):=hh.2
  have hG:(∑a∈G,W a)≤(4000*exp 1)*v^15/D^2 := by
    exact hgood R e₀ s₀ fuel G hR hDr hratio hd (filter_subset ..)
      (fun a ha=>(mem_filter.mp ha).2)
  have hp:=three_part_weight H W short distinct low (fun a _=>DayLossPartition170.weight_nonneg _)
  have hRabs:=inner_residual_absorption (δ:=δ) hw hv1 hδ1
  change (∑a∈H.filter low,W a)≤(4000*exp 1+7)*v^15/D^2
  calc
    _≤(4000*exp 1)*v^15/D^2+w^(-100:ℝ)+6*w^(-17:ℝ):=by
      refine hp.trans ?_
      apply add_le_add
      · apply add_le_add
        · convert hG using 2; ext x; simp [G]
        · convert hlong using 2; ext x; simp only [mem_filter]
      · convert hrepeat using 2; ext x; simp only [mem_filter]
    _≤(4000*exp 1)*v^15/D^2+7*v^15/D^2:=by
      change w^(-100:ℝ)+6*w^(-17:ℝ)≤7*v^15/D^2 at hRabs
      rw [add_assoc]
      exact add_le_add le_rfl hRabs
    _=_:=by ring

end
end DotJac20261227.EqCanonical1911InnerWhole
