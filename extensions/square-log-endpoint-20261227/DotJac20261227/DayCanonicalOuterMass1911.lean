import DotJac20261227.DayWindowTrace170
import DotJac20261227.DayWindowRoot170
import DotJac20261227.DayProductTraceMass170
import DotJac20261227.DayCanonicalCriticalActual170
import DotJac20261227.Eq1911Scale
import DotJac20261227.Eq1916FinalMiss

open Filter Finset Real JacobsthalQueue.FinalBridge226
open scoped Topology BigOperators
namespace DotJac20261227.DayCanonicalOuterMass1911
open DotJac20261227.DayWindowTrace170 DotJac20261227.DayWindowRoot170
open DotJac20261227.DayPathFamilies170 DotJac20261227.DayFirstStop170
open DotJac20261227.DayProductTraceMass170 DotJac20261227.DaySourceGrid170
open DotJac20261227.DayCutoffs170 DotJac20261227.DayScheduledOuter170
open DotJac20261227.DayCanonicalCriticalActual170 DotJac20261227.DayLossScale170
open DotJac20261227.DayGenuineRoot170
open OAI.Erdos970.NumberTheoryLean
open scoped ENNReal
noncomputable section
open Classical

def outerH (Y : ℕ) (lam z δ : ℝ) (stop : Stop) :=
  let w := log z
  let all := outer ⌊cutoff w δ⌋₊ ⌊z⌋₊
  visit stop (keep (initial Y lam z) (1/w^10) (tag w δ)) false all.card ∅ all true

def outerR (Y : ℕ) (lam z δ : ℝ) (a : DayPathFamilies170.State) :=
  param (initial Y lam z) (1/(log z)^10) (tag (log z) δ) a.1 a.2.1 a.2.2

def shortDistinctLow (Y : ℕ) (lam z δ : ℝ) (stop : Stop) :=
  (outerH Y lam z δ stop).filter fun a =>
    a.1.card≤⌈100*log (log z)⌉₊ ∧ Set.InjOn (idx (log z) δ) ↑a.1 ∧
    outerR Y lam z δ a≤(log z)^δ*(log (log z))^2

theorem gamma_eq {w : ℝ} (hw : 0< w) : w^(-10:ℝ)=1/w^10 := by
  rw [rpow_neg hw.le,show w^(10:ℝ)=w^(10:ℕ) from rpow_natCast w 10,one_div]

/-- Critical starting R really dominates the small outer cutoff K; the
continuous radius is R+w^-8, and the parent's previous exponent is B. -/
theorem root_above_K {Y : ℝ→ℕ} (hY : Growth Y) (lam δ : ℝ) (hδ : δ<1) :
    ∀ᶠ z : ℝ in atTop,(log z)^δ*(log (log z))^2 < initial (Y z) lam z := by
  have h := shifted_ratio_tends_two hY lam
  have hpow := (isLittleO_log_rpow_rpow_atTop (3:ℝ) (show 0<1-δ by linarith)).bound (show (0:ℝ)<1/2 by norm_num)
  have hpow' : ∀ᶠ z : ℝ in atTop, ‖(log (log z))^(3:ℝ)‖ ≤ (1/2:ℝ)*‖(log z)^(1-δ)‖ :=
    tendsto_log_atTop.eventually hpow
  filter_upwards [h.eventually_const_lt (show (3/2:ℝ)<2 by norm_num),
    hpow',tendsto_log_atTop.eventually_gt_atTop 2,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1] with z hr hp hw hv
  let w:=log z
  let v:=log w
  have hw0 : 0< w := by linarith
  have hv0 : 0< v := by
    change 1≤v at hv
    linarith
  have hB : 0< rootWindow z := div_pos hw0 hv0
  have hK : w^δ*v^2≤ rootWindow z/2 := by
    change _≤(w/v)/2
    have hp' : v^3≤(1/2)*w^(1-δ) := by
      simpa only [v,w,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast,Real.norm_eq_abs,
        abs_of_nonneg (show 0≤(log (log z))^3 by positivity),abs_of_pos (rpow_pos_of_pos hw0 _)] using hp
    apply (le_div_iff₀ (show (0:ℝ)<2 by norm_num)).mpr
    apply (le_div_iff₀ hv0).mpr
    calc
      _=2*w^δ*v^3 := by ring
      _≤2*w^δ*((1/2)*w^(1-δ)) := mul_le_mul_of_nonneg_left hp' (by positivity)
      _=w := by rw [show 2*w^δ*((1/2)*w^(1-δ))=w^δ*w^(1-δ) by ring,
        ←rpow_add hw0,show δ+(1-δ)=1 by ring,rpow_one]
  have hBw : 1≤ rootWindow z := by
    change 1≤ w/v
    apply (le_div_iff₀ hv0).mpr
    linarith only [log_le_sub_one_of_pos hw0]
  have hs : w^(-8:ℝ)≤1 := rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hR := (lt_div_iff₀ hB).mp (show (3/2:ℝ)< shiftedR (Y z) lam z/rootWindow z from hr)
  change (3/2:ℝ)*rootWindow z < initial (Y z) lam z+w^(-8:ℝ) at hR
  nlinarith only [hK,hR,hBw,hs]

/-- Literal actual short, distinct-cell, low-R mass bound at the real
critical family. The use of window endpoints [1,0] is a vacuous
non-mark test and therefore includes *every* short distinct terminal
visit, not just first terminals or missed genuine windows. -/
theorem actual_short_distinct_weight {d lam δ : ℝ} (hd : 0< d) (hδ : 0< δ) (hδ' : δ<1) :
    ∀ᶠ z : ℝ in atTop,∀ stop : Stop,
      (∑ a∈ shortDistinctLow (Yd d z) lam z δ stop,weight a.1)≤
        (3240*exp 1)*(log z)^(2*δ)*(log (log z))^7/(rootWindow z)^2 := by
  have hY : Growth (Yd d) := JacobsthalQueue.Canonical226.square_growth hd
  filter_upwards [tendsto_log_atTop.eventually (DotJac20261227.Eq1911Scale.outer_1911 hδ hδ'),
    tendsto_log_atTop.eventually (DotJac20261227.Eq1908OriginalGrid.gap_eventually hδ'),
    tendsto_log_atTop.eventually (DotJac20261227.MorningEqualLogBins170.eventual_grid hδ'),
    source_window_root hY lam δ hδ',root_above_K hY lam δ hδ',
    tendsto_log_atTop.eventually_gt_atTop 1,eventually_gt_atTop (1:ℝ)] with z hmain hgap hgrid hroot hKR hw hz1
  intro stop
  let Y := Yd d z
  let w := log z
  let v := log w
  let D := w^δ
  let K := D*v^2
  let R := initial Y lam z
  let r := shiftedR Y lam z
  let B := rootWindow z
  let all := outer ⌊cutoff w δ⌋₊ ⌊z⌋₊
  let rows := keep R (1/w^10) (tag w δ)
  let H := shortDistinctLow Y lam z δ stop
  have hz : 0< z := zero_lt_one.trans hz1
  have hw0 : 0< w := zero_lt_one.trans hw
  have hB : 0< B := div_pos hw0 (log_pos hw)
  obtain ⟨hrlo,hrhi,_,_,hinit⟩ := hroot
  have hr : 0< r := by
    change 0< shiftedR Y lam z
    have hh := (le_div_iff₀ hB).mp (show 199/100≤ r/B from hrlo)
    nlinarith only [hh,hB]
  have hBr : B≤ r := by
    have hh := (le_div_iff₀ hB).mp (show 199/100≤ r/B from hrlo)
    nlinarith only [hh,hB]
  let s : FinitePathMeasures.State := Sum.inl
    (⟨shiftedRatio Y lam z,by linarith only [hrlo]⟩ : TransitionKernels.EvenState)
  have hs : (199/100:ℝ)≤ FinitePathMeasures.stateRatio s ∨ DotJac20261227.Eq1916WordRows.bit s=false := Or.inl hrlo
  have hExp : B≤ ArrivalKernelGeometry.currentExponent (log r) (s,0) := by
    unfold ArrivalKernelGeometry.currentExponent
    change B≤ exp (log r-0)/shiftedRatio Y lam z
    rw [sub_zero,exp_log hr,←hinit]
  have hpr : ∀ p∈ all,p.Prime := fun p hp=>(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hrows : ∀ s Q,rows s Q⊆ Q := fun _ _=> filter_subset ..
  have hH : H⊆ visit stop rows false all.card ∅ all true := filter_subset ..
  let P := DotJac20261227.Eq1911AllTerminal.terminalProducts w D R (w^(-10:ℝ)) K true
  have hmem : ∀ a∈ H,a.1.card≤⌈100*v⌉₊ ∧ primeProduct a.1∈ P a.1.card := by
    intro a ha
    obtain ⟨hm,hsize,hdist,hlow⟩ := mem_filter.mp ha
    refine ⟨hsize,?_⟩
    have hall : all=outer ⌊cutoff w δ⌋₊ ⌊exp w⌋₊ := by simp only [all,w,exp_log hz]
    obtain ⟨f,u,r',e,htrace,hprod⟩ := internal_as_window_trace (lo:=1) (hi:=0)
      hw hgrid.1 all hall stop all.card a hm hdist hlow (by
        intro path htr j
        dsimp only
        rintro ⟨_,hlo,hhi,_,_⟩
        linarith only [hlo,hhi])
    have hP := DotJac20261227.Eq1916TrueLeaves.trace_product_mem hw hgap htrace
    simpa only [P,DotJac20261227.Eq1911AllTerminal.terminalProducts,primeProduct,hprod,gamma_eq hw0] using hP
  have hh := actual_weight_le_product_envelope stop rows hrows all all.card ⌈100*v⌉₊ false hpr H hH P hmem
  refine hh.trans ?_
  have hbound := hmain R r s hr (by rfl) hKR hBr hExp hs
  have he : D^2=w^(2*δ) := by
    change (w^δ)^2=w^(2*δ)
    rw [←rpow_natCast (w^δ) 2,←rpow_mul hw0.le]
    congr 1
    ring
  change (∑ n∈range (⌈100*v⌉₊+1),∑ d∈ P n,1/(d:ℝ))≤(3240*exp 1)*D^2*v^7/B^2 at hbound
  rw [he] at hbound
  exact hbound

end
end DotJac20261227.DayCanonicalOuterMass1911
