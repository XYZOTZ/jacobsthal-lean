import DotJac20261227.DayCanonicalActualTrace1913
import DotJac20261227.DayLargePath1913

open Real Filter Finset JacobsthalQueue.FinalBridge226
open scoped Topology BigOperators
namespace DotJac20261227.DayCanonicalActualDesignated1913
open DotJac20261227.DayCanonicalActualTrace1913 DotJac20261227.DayLargePath1913
open DotJac20261227.DayLowPathGeometry1913 DotJac20261227.DayThetaStrong1912
open DotJac20261227.DayCanonicalCriticalActual170 DotJac20261227.DayCanonicalOuterMass1911
open DotJac20261227.DaySourceGrid170 DotJac20261227.DayCutoffs170
open DotJac20261227.DayFirstStop170 DotJac20261227.DayPathFamilies170
open DotJac20261227.DayScheduledOuter170 DotJac20261227.DayGenuineRoot170
open DotJac20261227.DayWindowRoot170 DotJac20261227.DayLossScale170
open DotJac20261227.MorningEqualLogBins170
noncomputable section
open Classical

/-- Exact chosen named segment and linearly many distinct large segments,
for every genuine short distinct-cell low visit (including first stop
versus no stop independent of the choice of stopping rule). -/
theorem actual_designated_large {d lam δ α : ℝ}
    (hd : 0< d) (hδ : 0< δ) (hδα : δ< α) (hα : α<1) :
    ∃ c : ℝ,0< c ∧ ∀ᶠ z : ℝ in atTop, ∀ stop : Stop,
      ∀ a∈ shortDistinctLow (Yd d z) lam z δ stop,
      let w:=log z
      let v:=log w
      let B:=w/v
      (∃ p∈ a.1,B/(10^5*v^2)≤ tag w δ p ∧ tag w δ p≤ B/100) ∧
      c*v≤((a.1.filter fun p=> w^α≤ tag w δ p).card:ℝ) ∧
      c*v≤(((a.1.filter fun p=> w^α≤ tag w δ p).image (idx w δ)).card:ℝ) := by
  have hδ' : δ<1 := hδα.trans hα
  obtain ⟨c,hc,hlarge⟩:=many_large hδ hδα hα
  refine ⟨c,hc,?_⟩
  have hY := JacobsthalQueue.Canonical226.square_growth hd
  have hka := (isLittleO_log_rpow_rpow_atTop (3:ℝ) (show 0<1-δ by linarith)).bound
    (show (0:ℝ)<1/800 by norm_num)
  have hBb := (isLittleO_log_rpow_atTop (show 0<(1:ℝ) by norm_num)).bound
    (show (0:ℝ)<1/1000 by norm_num)
  filter_upwards [actual_cells_eventually hδ hδ',
    actual_outer_start_theta hY lam,
    tendsto_log_atTop.eventually (eventual_grid hδ'),
    source_window_root hY lam δ hδ',
    tendsto_log_atTop.eventually hlarge,
    tendsto_log_atTop.eventually hka,tendsto_log_atTop.eventually hBb,
    tendsto_log_atTop.eventually_gt_atTop (1:ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (1:ℝ),
    eventually_gt_atTop (1:ℝ)] with z hc' htheta hg hr hlarge' hka' hBb' hw hv hz
  intro stop a ha
  dsimp only
  let Y:=Yd d z
  let w:=log z
  let v:=log w
  let B:=w/v
  let K:=w^δ*v^2
  let Γ:=1/w^10
  let R₁:=initial Y lam z
  have hw0 : 0< w := zero_lt_one.trans hw
  have hv1 : 1≤ v := hv
  have hv0 : 0< v := by linarith
  have hB : 0< B := div_pos hw0 hv0
  have hξ : w^(-8:ℝ)≤1 := rpow_le_one_of_one_le_of_nonpos hw.le (by norm_num)
  have hΓ0 : 0≤ Γ := by dsimp [Γ]; positivity
  have hΓ1 : Γ≤1 := by
    apply (div_le_one (pow_pos hw0 _)).mpr
    exact one_le_pow₀ hw.le
  have hBb'' : v≤ w/1000 := by
    have h : v≤(1/1000:ℝ)*w := by
      simpa only [v,w,norm_eq_abs,abs_of_pos hv0,abs_of_pos hw0,rpow_one] using hBb'
    linarith
  have hBbig : 1000≤ B := by
    apply (le_div_iff₀ hv0).mpr
    linarith
  have hΓ : Γ≤ B/1000 := by linarith
  have hK : K≤ B/800 := by
    have h : v^3≤(1/800:ℝ)*w^(1-δ) := by
      simpa only [v,w,norm_eq_abs,abs_of_nonneg (show 0≤ v^3 by positivity),
        abs_of_pos (rpow_pos_of_pos hw0 _),show (3:ℝ)=(3:ℕ) by norm_num,rpow_natCast] using hka'
    apply (le_div_iff₀ (show (0:ℝ)<800 by norm_num)).mpr
    apply (le_div_iff₀ hv0).mpr
    calc
      _=800*w^δ*v^3 := by dsimp [K];ring
      _≤800*w^δ*((1/800:ℝ)*w^(1-δ)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _=w := by rw [show 800*w^δ*((1/800:ℝ)*w^(1-δ))=w^δ*w^(1-δ) by ring,
        ←rpow_add hw0,show δ+(1-δ)=1 by ring,rpow_one]
  have hR₁ : B≤ R₁ := by
    have hh := (le_div_iff₀ hB).mp hr.1
    change (199/100:ℝ)*B≤ R₁+w^(-8:ℝ) at hh
    linarith only [hh,hBbig,hξ]
  obtain ⟨ha',hshort,hdist,hend⟩ := mem_filter.mp ha
  let all:=outer ⌊cutoff w δ⌋₊ ⌊z⌋₊
  have hexp : exp w=z := exp_log (zero_lt_one.trans hz)
  have hroot : sideTheta (999/1000:ℝ) true*(1/(E*log w*V (exp w)))≤ R₁ := by
    rw [hexp]
    simpa only [R₁,initial,Y,Yd,w] using htheta true
  have hvisit : a∈ visit stop (keep R₁ Γ (tag w δ)) false all.card ∅
      (outer ⌊cutoff w δ⌋₊ ⌊exp w⌋₊) true := by
    rw [hexp]
    exact ha'
  obtain ⟨path,R,x,hcard,hpair,hsel,hR0,hRn,hmon,hx,hRpos,hrec,hstep,hout⟩ :=
    actual_trace_geometry (w:=w) hw hg stop a all.card hroot (by rw [hexp];exact hc'.1)
      (by rw [hexp];exact hc'.2) hvisit
  have hend' : R path.length≤ K := hRn.trans_le hend
  have hroot' : B≤ R 0 := by rw [hR0];exact hR₁
  have hshort' : (path.length:ℝ)≤101*v := by
    have hs : (path.length:ℝ)≤⌈100*v⌉₊ := by exact_mod_cast hcard.symm ▸ hshort
    have hh := Nat.ceil_lt_add_one (show 0≤100*v by positivity)
    linarith only [hs,hh,hv1]
  obtain ⟨j,hj,hjlo,hjhi⟩ := designated_segment R x Γ B K v hB hv1 hΓ0 hΓ
    hshort' hK (by linarith only [hroot',hB]) hend' hmon hrec hstep hRpos
  obtain ⟨k,hk,hkc,hkl⟩ := hlarge' path.length R x hshort' hroot' hend' hmon hrec hstep hout
  have hset : (path.take k).toFinset⊆ a.1.filter (fun p=> w^α≤ tag w δ p) := by
    intro p hp
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hp)
    have hi' : i< k := by simpa only [List.length_take,min_eq_left hk.le] using hi
    have hi'' : i< path.length := hi'.trans hk
    have he' : path[i]=p := by simpa only [List.getElem_take] using he
    apply mem_filter.mpr
    refine ⟨hsel.symm ▸ List.mem_toFinset.mpr (he' ▸ List.getElem_mem hi''),?_⟩
    rw [←he',←hx i hi'']
    exact hkl i hi'
  have hcount : (path.take k).toFinset.card=k := by
    rw [List.toFinset_card_of_nodup (show (path.take k).Nodup from (hpair.imp (fun h=> ne_of_gt h)).take),
      List.length_take,min_eq_left hk.le]
  have hcardlarge : c*v≤((a.1.filter fun p=> w^α≤ tag w δ p).card:ℝ) := by
    exact hkc.trans (by exact_mod_cast hcount ▸ card_le_card hset)
  refine ⟨⟨path[j],hsel.symm ▸ List.mem_toFinset.mpr (List.getElem_mem hj),?_,?_⟩,
    hcardlarge,?_⟩
  · rwa [←hx j hj]
  · rwa [←hx j hj]
  rw [card_image_of_injOn (hdist.mono (filter_subset ..))]
  exact hcardlarge

#print axioms actual_designated_large
end
end DotJac20261227.DayCanonicalActualDesignated1913
