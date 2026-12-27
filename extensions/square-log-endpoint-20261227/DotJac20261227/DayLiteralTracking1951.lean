import DotJac20261227.DayThetaPhysical1912
import DotJac20261227.DayInnerRootScale1912
import DotJac20261227.DayCanonicalOuterMass1911
import DotJac20261227.CloudCanonicalHighVisitedLoss170

open Real Filter Finset JacobsthalQueue.Cell JacobsthalQueue.FinalBridge226
open scoped BigOperators Topology
namespace DotJac20261227.DayLiteralTracking1951
open DotJac20261227.DayThetaStrong1912 DotJac20261227.DayThetaPhysical1912
open DotJac20261227.DayInnerStrong1912 DotJac20261227.DayInnerRootScale1912
open DotJac20261227.DayCanonicalOuterMass1911 DotJac20261227.DayCanonicalCriticalActual170
open DotJac20261227.DaySourceGrid170 DotJac20261227.DayCutoffs170
open DotJac20261227.DayGenuineRoot170 DotJac20261227.DayWindowRoot170 DotJac20261227.DayLossScale170
open DotJac20261227.DayScheduledOuter170 DotJac20261227.DayFirstStop170
open DotJac20261227.DayPathFamilies170 DotJac20261227.CloudCanonicalHighVisitedLoss170
open DotJac20261227.CloudPathScale170 DotJac20261227.CloudHighScale170
open DotJac20261227.MorningBetaMesh170
noncomputable section
open Classical

/-- Every genuine low outer visit starts an inner recurrence with the
correct physical and sieve-normalized margins, independently of the
stopping rule and of path length. -/
theorem actual_outer_low_tracking {d lam δ : ℝ} (hd : 0< d) (hδ : 0< δ) (hδ' : δ<1)
    (hlam : 0< lam) :
    ∀ᶠ z : ℝ in atTop, ∀ stop : Stop, ∀ a ∈ outerH (Yd d z) lam z δ stop,
      let Y := Yd d z
      let w := log z
      let v := log w
      let D := w^δ
      let K := D*v^2
      let U := cutoff w δ
      let b := beta E v (Nat.primesLE ⌊U⌋₊)
      let R := outerR Y lam z δ a
      let r := log ((Y:ℝ)/(∏ p∈ a.1,(p:ℝ)))/v
      R≤ K →
      0< Y ∧ (∀ p∈ a.1,p.Prime ∧ U<(p:ℝ)) ∧
      sideMin a.2.2*b≤ R ∧ sideMin a.2.2*b≤ r ∧
      r≤2*K ∧ v^6< r ∧ (9/10:ℝ)*D≤ r+w^(-8:ℝ) ∧
      sideMin a.2.2≤(r+w^(-8:ℝ))/D ∧ |R-r|≤(lam+1)*v ∧ |R-(r+lam*v)|≤1 := by
  have hY := JacobsthalQueue.Canonical226.square_growth hd
  have hC : 0≤ lam+1 := by linarith
  have hsmall := (isLittleO_log_rpow_rpow_atTop (6:ℝ) hδ).bound
    (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [actual_cells_eventually hδ hδ',
    actual_outer_start_theta hY lam,
    tendsto_log_atTop.eventually (actual_grid_labels hδ.le hδ'),
    tendsto_log_atTop.eventually (actual_outer_to_inner_start hδ (lam+1) hC),
    tendsto_log_atTop.eventually (actual_outer_to_inner_physical hδ (lam+1) hC),
    source_window_root hY lam 0 (by norm_num),
    JacobsthalQueue.square_length_bounds hd,
    tendsto_log_atTop.eventually_ge_atTop (1000:ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (1:ℝ),
    eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually hsmall] with z hc hs hlabels hto hphys hroot hYb hw hv hz hsm
  intro stop a ha
  dsimp only
  intro hlow
  let Y := Yd d z
  let w := log z
  let v := log w
  let D := w^δ
  let K := D*v^2
  let U := cutoff w δ
  let low := Nat.primesLE ⌊U⌋₊
  let all := outer ⌊U⌋₊ ⌊z⌋₊
  let l := tag w δ
  let R₁ := initial Y lam z
  let b := beta E v low
  let R := outerR Y lam z δ a
  let r := log ((Y:ℝ)/(∏ p∈ a.1,(p:ℝ)))/v
  have hw0 : 0< w := by change 1000≤ w at hw; linarith
  have hw1 : 1≤ w := by change 1000≤ w at hw; linarith
  have hv1 : 1≤ v := hv
  have hv0 : 0< v := by linarith
  have hd1 : 1≤ D := one_le_rpow hw1 hδ.le
  have hd0 : 0< D := rpow_pos_of_pos hw0 _
  have hK : 1≤ K := one_le_mul_of_one_le_of_one_le hd1 (one_le_pow₀ hv1)
  have hz0 : 0< z := zero_lt_one.trans hz
  have hYpos : 0<(Y:ℝ) := lt_of_lt_of_le (by positivity : 0<2*z*√z) hYb.1
  have hYn : 0< Y := by exact_mod_cast hYpos
  have hcover : low∪all=Nat.primesLE ⌊z⌋₊ := DayCutoffs170.cover hc.1
  have hpr : ∀ p∈ low∪all,p.Prime := by
    rw [hcover]
    intro p hp
    exact (Nat.mem_primesLE.mp hp).2
  have hu : U=w^(w^δ) := edge_zero w δ hw0
  have hb0 : 0< b := by
    dsimp only [b,beta]
    exact one_div_pos.mpr (mul_pos (mul_pos E_pos hv0)
      (product_pos (fun p hp=> hpr p (mem_union_left _ hp))))
  have hi : ThetaStrong (999/1000:ℝ) E v R₁ (1/w^10) l low all ∅ all true := by
    refine ⟨Or.inl rfl,Subset.rfl,Finset.disjoint_empty_left _,?_⟩
    rw [hcover]
    simpa only [beta,productV,V,param,sum_empty,sub_zero,R₁,initial,w,v,Y,Yd] using hs true
  have hstrong : sideTheta (999/1000:ℝ) a.2.2*b≤ R :=
    theta_visited_radius_lower (999/1000) E v R₁ (1/w^10) l low all
      (by norm_num) (by norm_num) E_pos hv0 hpr hc.2 stop false all.card ∅ all true hi ha
  have hcoef : sideMin a.2.2≤ sideTheta (999/1000:ℝ) a.2.2 := by
    cases a.2.2 <;> norm_num [sideMin,sideTheta]
  have hR : sideMin a.2.2*b≤ R :=
    (mul_le_mul_of_nonneg_right hcoef hb0.le).trans hstrong
  have hR0 : 0≤ R := by
    apply le_trans _ hR
    apply mul_nonneg _ hb0.le
    cases a.2.2 <;> norm_num [sideMin]
  let B := rootWindow z
  have hB : 0< B := div_pos hw0 hv0
  have hBw : B≤ w := div_le_self hw0.le hv1
  have hrootSize : R₁≤3*w := by
    have hh : shiftedR Y lam z≤3*B := (div_le_iff₀ hB).mp hroot.2.1
    change R₁+w^(-8:ℝ)≤3*B at hh
    linarith only [hh,hBw,rpow_nonneg hw0.le (-8:ℝ)]
  have hall (p : ℕ) (hp : p∈ all) :
      p.Prime ∧ U<(p:ℝ) ∧ 1≤ l p ∧ v*l p≤ log (p:ℝ) ∧ log (p:ℝ)≤ v*l p+1/w^20 := by
    have hp' : p∈ outer ⌊CloudHighScale170.U w δ⌋₊ ⌊exp w⌋₊ := by
      simpa only [all,hu,CloudHighScale170.U,CloudSieveScalar170.U,CloudSieveScalar170.D,w,exp_log hz0] using hp
    simpa only [hu,CloudHighScale170.U,CloudSieveScalar170.U,CloudSieveScalar170.D,l,v] using hlabels p hp'
  have hrows : ∀ s Q,keep R₁ (1/w^10) l s Q⊆ Q := fun _ _=> filter_subset ..
  have hsub : a.1⊆ all := by
    simpa only [empty_union] using
      (visit_bounds stop (keep R₁ (1/w^10) l) hrows false all.card ∅ all true ha).2.1
  have hsel (p : ℕ) (hp : p∈ a.1) := hall p (hsub hp)
  have hpar : R=MorningStopTracking1891.parameter a.1 l w Y (lam*v) :=
    scheduled_parameter a.1 a.2.1 l w Y (lam*v) a.2.2
  have htrack := tracking_whole_tree a.1 l w Y (lam*v) hw hv hYpos hrootSize
    (show 0≤ MorningStopTracking1891.parameter a.1 l w Y (lam*v) by rw [←hpar];exact hR0)
    (fun p hp=>(hsel p hp).1.pos) (fun p hp=>(hsel p hp).2.2.1)
    (fun p hp=>(hsel p hp).2.2.2.1) (fun p hp=>(hsel p hp).2.2.2.2)
  rw [←hpar] at htrack
  have htrack' : |R-(r+lam*v)|≤1 := by simpa only [r,v,Nat.cast_prod] using htrack
  obtain ⟨hupper,hshift⟩ := tracking_to_inner_scales hv1 hK hlam.le htrack' (show R≤ K from hlow)
  have hb' : b=beta E v (Nat.primesLE ⌊w^(w^δ)⌋₊) := by rw [show b=beta E v low from rfl,show low=Nat.primesLE ⌊U⌋₊ from rfl,hu]
  have hR' : sideMin a.2.2*b≤ r := by
    rw [hb']
    exact hto R r a.2.2 (by rwa [←hb']) hshift
  have hp : sideMin a.2.2≤ r/D := hphys R r a.2.2 (by rwa [←hb']) hshift
  have hphys' := (le_div_iff₀ hd0).mp hp
  have hcoeff : (99/100:ℝ)≤ sideMin a.2.2 := by cases a.2.2 <;> norm_num [sideMin]
  have hrlo : (99/100:ℝ)*D≤ r := le_trans (mul_le_mul_of_nonneg_right hcoeff hd0.le) hphys'
  have hsm' : v^6≤ D/2 := by
    have hv6 : 0≤ v^6 := by positivity
    have hh : v^6≤(1/2:ℝ)*D := by
      simpa only [v,w,D,norm_eq_abs,abs_of_nonneg hv6,abs_of_pos hd0,
        show (6:ℝ)=(6:ℕ) by norm_num,rpow_natCast] using hsm
    linarith
  refine ⟨hYn,fun p hp=>⟨(hsel p hp).1,(hsel p hp).2.1⟩,hR,hR',hupper,?_,?_,?_,hshift,htrack'⟩
  · linarith only [hrlo,hsm',hd0]
  · linarith only [hrlo,hd0,rpow_nonneg hw0.le (-8:ℝ)]
  · exact hp.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (rpow_nonneg hw0.le (-8:ℝ))) hd0.le)

#print axioms actual_outer_low_tracking
end
end DotJac20261227.DayLiteralTracking1951
