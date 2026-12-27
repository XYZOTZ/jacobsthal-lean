import DotJac20261227.CloudHighLoss170
import DotJac20261227.DayPathFamilies170
import DotJac20261227.DaySourceGrid170
import DotJac20261227.DayWindowRoot170
import DotJac20261227.DayCanonicalCriticalActual170

open Finset Real Filter JacobsthalQueue.FinalBridge226 JacobsthalQueue.Cell
open scoped BigOperators Topology
namespace DotJac20261227.CloudCanonicalHighVisitedLoss170
open DotJac20261227.CloudHighScale170 DotJac20261227.CloudPathScale170 DotJac20261227.CloudHighLoss170
open DotJac20261227.DayOuter1893 DotJac20261227.DayOuterModel170 DotJac20261227.DayTrueLocalLoss170
open DotJac20261227.DayScheduledOuter170 DotJac20261227.DayPathFamilies170 DotJac20261227.DayFirstStop170
open DotJac20261227.DaySourceGrid170 DotJac20261227.DayCutoffs170 DotJac20261227.DayGenuineRoot170
open DotJac20261227.DayRootAssembly170 DotJac20261227.DayLossScale170
open DotJac20261227.MorningEqualLogBins170
noncomputable section
open Classical

/-- From the actual counted equal-log cells, obtain the label/tracking
bounds for every prime in the genuine outer interval. No label property
is assumed for an arbitrary proposed path. -/
theorem actual_grid_labels {δ:ℝ} (hδ:0 ≤ δ) (hδ':δ<1) :
    ∀ᶠ w:ℝ in atTop,∀ p∈outer ⌊U w δ⌋₊ ⌊Real.exp w⌋₊,
      p.Prime ∧ U w δ<(p:ℝ) ∧ 1 ≤ tag w δ p ∧
      Real.log w*tag w δ p ≤ Real.log (p:ℝ) ∧
      Real.log (p:ℝ) ≤ Real.log w*tag w δ p+1/w^20 := by
  filter_upwards [eventual_grid hδ',eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ)] with w hg hw hv
  intro p hp
  have hw0 : 0<w := by linarith
  have hv0 : 0<Real.log w := by linarith
  have hcut : cutoff w δ=U w δ := edge_zero w δ hw0
  obtain ⟨hpz,hpr⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
  have hpz' : (p:ℝ) ≤ Real.exp w := (Nat.le_floor_iff' hpr.ne_zero).mp hpz
  have hlo := (mem_filter.mp hp).2
  have hlo' : U w δ<(p:ℝ) := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.le_floor_iff' hpr.ne_zero).mpr h)) hlo
  obtain ⟨hi,hxi,hxu⟩:=idx_matches hpr hg.1 (by simpa only [hcut] using hlo) hpz'
  let i:=idx w δ p
  have hed := hg.2 i hi
  have logedge (j : ℕ) : Real.log (edge w δ j)=lo w δ+(j:ℝ)*step w δ := by simp [edge]
  have hstep : 0 ≤ step w δ := by
    have h:=hed.2.2.1
    rw [logedge,logedge] at h
    push_cast at h
    linarith [show 0 ≤ 1/(2*w^20) by positivity]
  have hlabel : Real.log w*tag w δ p=Real.log (edge w δ i) := by
    unfold tag
    field_simp [hv0.ne']
    rfl
  have hd1 : 1 ≤ w^δ := Real.one_le_rpow (by linarith : 1 ≤ w) hδ
  have htag : 1 ≤ tag w δ p := by
    by_contra! h
    have hlt:=mul_lt_mul_of_pos_left h hv0
    rw [hlabel,mul_one,logedge] at hlt
    unfold lo at hlt
    nlinarith only [hlt,mul_nonneg (Nat.cast_nonneg i) hstep,
      mul_le_mul_of_nonneg_right hd1 hv0.le]
  have hp0 : 0<(p:ℝ) := by exact_mod_cast hpr.pos
  refine ⟨hpr,hlo',htag,?_,?_⟩
  · rw [hlabel]
    exact Real.log_le_log hed.1 hxi.le
  · rw [hlabel]
    have h := Real.log_le_log hp0 hxu
    linarith only [h,hed.2.2.2]

/-- Literal high-R budget for the original critical-length tree. It is
uniform for *every* stopping rule, hence also the original sourceStop.
The high-R nodes themselves have R>0; all their tracking bounds follow
from their actual selected set, root size, and bin coordinates. No
external high-range hypothesis on visited H is used. -/
theorem actual_high_budget {d lam δ:ℝ} (hd:0<d) (hδ:0<δ) (hδ':δ<1) :
    ∀ᶠ z:ℝ in atTop,∀ (A:ℕ→ℕ) (stop:Stop),
    let Y := JacobsthalQueue.squareLength d z
    let w := Real.log z
    let v := Real.log w
    let B := rootWindow z
    let K := w^δ*v^2
    let w₀ := retained z
    let u := ⌊cutoff w δ⌋₊
    let low := u.primesLE
    let all := outer u ⌊z⌋₊
    let l := tag w δ
    let R₁ := initial Y lam z
    let R := param R₁ (1/w^10) l
    let M := (Y:ℝ)*V w₀
    let κ := endpointBeta z w₀
    let rows := keep R₁ (1/w^10) l
    let H := visit stop rows false all.card ∅ all true
    let R' := fun a:State=>R a.1 a.2.1 a.2.2
    let df := fun a:State=>localDefect Y M E v κ a.1 low a.2.1 (fun p=>(A p:ℤ)) R a.2.2
    (∑ a∈H.filter (fun a=>K<R' a),weight a.1*df a) ≤ 1/B^2 := by
  obtain ⟨C,hC,hhigh⟩ := eventual_actual_high_defect δ lam hδ.le
  have hsmall := (high_weight_loss_negligible δ C hδ.le hC.le).comp
    Real.tendsto_log_atTop
  have hy := JacobsthalQueue.Canonical226.square_growth hd
  have hroot := DotJac20261227.DayWindowRoot170.source_window_root hy lam 0 (by norm_num)
  filter_upwards [Real.tendsto_log_atTop.eventually hhigh,
    Real.tendsto_log_atTop.eventually (actual_grid_labels hδ.le hδ'),
    Real.tendsto_log_atTop.eventually (actual_outer_mass δ hδ.le),
    Real.tendsto_log_atTop.eventually (cutoff_lt_root δ hδ'),
    Real.tendsto_log_atTop.eventually_ge_atTop (1000:ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (1:ℝ),
    hroot,JacobsthalQueue.square_length_bounds hd,eventually_gt_atTop (1:ℝ),
    hsmall.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))]
    with z hhigh hlabels hmass hcut' hw hv hroot hYb hz hsmall
  intro A stop
  dsimp only
  let Y:=JacobsthalQueue.squareLength d z
  let w:=Real.log z
  let v:=Real.log w
  let B:=rootWindow z
  let K:=D w δ*v^2
  let w₀:=retained z
  let u:=⌊cutoff w δ⌋₊
  let low:=u.primesLE
  let all:=outer u ⌊z⌋₊
  let l:=tag w δ
  let R₁:=initial Y lam z
  let R:=param R₁ (1/w^10) l
  let M:=(Y:ℝ)*V w₀
  let κ:=endpointBeta z w₀
  let rows:=keep R₁ (1/w^10) l
  let H:=visit stop rows false all.card ∅ all true
  let R':=fun a:State=>R a.1 a.2.1 a.2.2
  let df:=fun a:State=>localDefect Y M E v κ a.1 low a.2.1 (fun p=>(A p:ℤ)) R a.2.2
  let L:=C/D w δ*Real.exp (-(v^2)/384)
  have hw0:0<w:=by dsimp [w]; linarith
  have hv0 : 0<v := zero_lt_one.trans_le (show 1 ≤ v from hv)
  have hB:0<B:=div_pos hw0 hv0
  have hBw:B ≤ w:=div_le_self hw0.le hv
  have hD:0<D w δ:=Real.rpow_pos_of_pos hw0 _
  have hYpos:0<(Y:ℝ):=lt_of_lt_of_le (by positivity : 0<2*z*√z) hYb.1
  have hY:0<Y:=by exact_mod_cast hYpos
  have hz0:0<z:=by linarith
  have hcut:cutoff w δ=U w δ:=edge_zero w δ hw0
  have hu:u=⌊U w δ⌋₊:=by rw [show u=⌊cutoff w δ⌋₊ from rfl,hcut]
  have hzu:U w δ<z:=by simpa only [w,Real.exp_log hz0] using hcut'
  have huz:u ≤ ⌊z⌋₊:=by rw [hu]; exact Nat.floor_mono hzu.le
  have hrootSize:R₁ ≤ 3*w:=by
    have hh:DotJac20261227.DayWindowRoot170.shiftedR Y lam z ≤ 3*B:=
      (div_le_iff₀ hB).mp hroot.2.1
    change R₁+w^(-8:ℝ) ≤ 3*B at hh
    linarith only [hh,hBw,Real.rpow_nonneg hw0.le (-8:ℝ)]
  have hall (p:ℕ) (hp:p∈all) :
      p.Prime ∧ U w δ<(p:ℝ) ∧ 1 ≤ l p ∧
      v*l p ≤ Real.log (p:ℝ) ∧ Real.log (p:ℝ) ≤ v*l p+1/w^20 := by
    apply hlabels p
    simpa only [all,hu,w,Real.exp_log hz0] using hp
  have hrows:∀ s Q,rows s Q⊆Q:=fun _ _=>filter_subset .. 
  have hpoint (a:State) (ha:a∈H) (hRa:K<R' a) : df a ≤ L := by
    have hsub:a.1⊆all:=by
      simpa only [empty_union] using (visit_bounds stop rows hrows false all.card ∅ all true ha).2.1
    have hsel (p:ℕ)(hp:p∈a.1):=hall p (hsub hp)
    have hpar:R' a=MorningStopTracking1891.parameter a.1 l w Y (lam*v):=
      scheduled_parameter a.1 a.2.1 l w Y (lam*v) a.2.2
    have hRpos:0 ≤ R' a:=le_of_lt ((mul_nonneg hD.le (sq_nonneg v)).trans_lt hRa)
    have hRp : 0 ≤ MorningStopTracking1891.parameter a.1 l w Y (lam*v):=by rw [←hpar];exact hRpos
    have ht := tracking_whole_tree a.1 l w Y (lam*v) hw hv hYpos hrootSize
      hRp (fun p hp=>(hsel p hp).1.pos) (fun p hp=>(hsel p hp).2.2.1)
      (fun p hp=>(hsel p hp).2.2.2.1) (fun p hp=>(hsel p hp).2.2.2.2)
    rw [←hpar] at ht
    have hh:=hhigh Y a.1 a.2.1 (fun p=>(A p:ℤ)) R a.2.2 hY
      (fun p hp=>⟨(hsel p hp).1,(hsel p hp).2.1⟩) ht hRa
    simpa only [df,low,hu,κ,w₀,retained,retainedW,CloudSieveScalar170.retainedW,M,v,w,L,endpointBeta,beta,productV,V] using hh
  have hL:0 ≤ L:=by dsimp [L]; positivity
  have hmass' : (∏ p∈all,(1+1/(p:ℝ))) ≤ 4*B/D w δ := by
    have hh:=hmass (Nat.floor_mono hcut'.le)
    simpa only [all,hu,w,Real.exp_log hz0,one_div,B,rootWindow] using hh
  let T:=H.filter (fun a=>K<R' a)
  have hW:(∑ a∈T,weight a.1) ≤ 4*B/D w δ := by
    calc
      _ ≤ ∑ a∈H,weight a.1:=sum_le_sum_of_subset_of_nonneg (filter_subset ..)
        (fun a _ _=>prod_nonneg fun p _=>by positivity)
      _ ≤ ∏ p∈all,(1+1/(p:ℝ)):=total_path_weight stop rows hrows false all.card all true
      _ ≤ _:=hmass'
  have hsum:(∑ a∈T,weight a.1*df a) ≤ L*(4*B/D w δ):=by
    calc
      _ ≤ ∑ a∈T,L*weight a.1:=by
        apply sum_le_sum
        intro a ha
        obtain ⟨hHa,hRa⟩:=mem_filter.mp ha
        simpa only [mul_comm L] using mul_le_mul_of_nonneg_left (hpoint a hHa hRa)
          (show 0 ≤ weight a.1 from prod_nonneg fun p _=>by positivity)
      _=L*(∑ a∈T,weight a.1):=(mul_sum ..).symm
      _ ≤ _:=mul_le_mul_of_nonneg_left hW hL
  change (∑ a∈T,weight a.1*df a) ≤ 1/B^2
  apply (le_div_iff₀ (sq_pos_of_pos hB)).mpr
  calc
    _ ≤ (L*(4*B/D w δ))*B^2:=mul_le_mul_of_nonneg_right hsum (sq_nonneg B)
    _=B^2*(4*(w/v)/D w δ)*(C/D w δ*Real.exp (-(v^2)/384)):=by
        change (L*(4*B/D w δ))*B^2=B^2*(4*B/D w δ)*L
        ring
    _ ≤ 1:=hsmall.le

#print axioms actual_grid_labels
#print axioms actual_high_budget

end
end DotJac20261227.CloudCanonicalHighVisitedLoss170
