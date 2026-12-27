import DotJac20261227.Eq1905FailureRate
import JacobsthalResearch.CostMass

/-! Exact manuscript (1903)--(1904) calibration of the invariant drift.
Two simpler mass primitives eliminate the boundaries at 2 and 1, with the
lower deficit extended across its known initial piece. -/
namespace DotJac20261227.Eq1905Calibration
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal ProbabilityTheory
open OAI.Erdos970 NumberTheoryLean
open FinitePathGeometry BuchstabBridge DerivativeWeights NormalizedDeficits
open Erdos970Dependency.StandardBoundary Erdos970Dependency.InvariantCostBound
open Erdos970Dependency.InvariantDensities Erdos970Dependency.InvariantFiniteness
open Erdos970Dependency.StateKernelInvariance Erdos970Dependency.OrdinaryKernelInvariance
open JacobsthalResearch
noncomputable section

def twiceWeighted (f : ℝ → ℝ) (s : ℝ) := 2*s*f s

theorem twiceWeighted_gap : IntegrableOn (twiceWeighted gap) (Ioi 1) ∧
    (∫ s in Ioi 1, twiceWeighted gap s) = 4*(exp eulerMascheroniConstant)^2 := by
  have hsh := halfline_shift 0 1 (twiceWeighted gap)
  rw [zero_add] at hsh
  have he : ∀ y∈Ioi (0:ℝ), twiceWeighted gap (y+1) = (2*sieveA)*Dickman.rho y := by
    intro y hy
    have hy0 : 0<y := hy
    rw [twiceWeighted,gap_eq_rho (by linarith),add_sub_cancel_right]
    field_simp
  constructor
  · have hh : IntegrableOn (fun y => (2*sieveA)*Dickman.rho y) (Ioi 0) := DickmanIntegral.rho_int.const_mul (2*sieveA)
    exact hsh.2.mpr (hh.congr_fun (fun y hy => (he y hy).symm) measurableSet_Ioi)
  · rw [hsh.1,setIntegral_congr_fun measurableSet_Ioi he,integral_const_mul,DickmanIntegral.rho_integral_exact,sieveA]
    ring

theorem twiceWeighted_integrable : IntegrableOn (twiceWeighted lowerDeficit) (Ioi 1) ∧
    IntegrableOn (twiceWeighted upperDeficit) (Ioi 1) := by
  have hl : ContinuousOn (twiceWeighted lowerDeficit) (Ioi 1) :=
    (continuous_const.mul continuous_id).continuousOn.mul lowerDeficit_continuous.continuousOn
  have hu : ContinuousOn (twiceWeighted upperDeficit) (Ioi 1) :=
    (continuous_const.mul continuous_id).continuousOn.mul (upperDeficit_continuousOn.mono Ioi_subset_Ici_self)
  constructor
  · apply twiceWeighted_gap.1.mono' (hl.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    obtain ⟨ha,hc⟩ := deficits_pos (le_of_lt hs)
    have h0 : 0≤2*s := by linarith [show 1<s from hs]
    rw [twiceWeighted,Real.norm_of_nonneg (mul_nonneg h0 ha.le),twiceWeighted,←deficit_sum]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hc.le) h0
  · apply twiceWeighted_gap.1.mono' (hu.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    obtain ⟨ha,hc⟩ := deficits_pos (le_of_lt hs)
    have h0 : 0≤2*s := by linarith [show 1<s from hs]
    rw [twiceWeighted,Real.norm_of_nonneg (mul_nonneg h0 hc.le),twiceWeighted,←deficit_sum]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha.le) h0

def primEven (s : ℝ) := s^2*lowerDeficit s
def primOdd (s : ℝ) := (s^2-1)*upperDeficit s
def massDiffE (s : ℝ) := twiceWeighted lowerDeficit s-evenDensity s
def massDiffO (s : ℝ) := twiceWeighted upperDeficit s-oddDensity s

lemma primEven_cont : Continuous primEven := (continuous_id.pow 2).mul lowerDeficit_continuous
lemma primOdd_cont : ContinuousOn primOdd (Ici 1) :=
  ((continuousOn_id.pow 2).sub continuousOn_const).mul upperDeficit_continuousOn

lemma lower_initial {s : ℝ} (hs : s≤2) : lowerDeficit s = 1 := by
  rw [lowerDeficit,LinearSieveFunctions.f_initial sieveA hs,sub_zero]

lemma primEven_deriv {s : ℝ} (h2 : s ≠ 2) : HasDerivAt primEven (massDiffE s) s := by
  rcases lt_or_gt_of_ne h2 with hs|hs
  · have hl : HasDerivAt lowerDeficit 0 s := by
      apply (hasDerivAt_const s (1:ℝ)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hs] with t ht
      exact lower_initial ht.le
    have hp := ((hasDerivAt_id' s).pow 2).mul hl
    apply hp.congr_deriv
    rw [massDiffE,twiceWeighted,evenDensity,indicator_of_notMem (show s∉Ici (2:ℝ) from not_le.mpr hs)]
    simp [lower_initial hs.le]
  · have hp := ((hasDerivAt_id' s).pow 2).mul (lowerDeficit_hasDerivAt hs)
    apply hp.congr_deriv
    rw [massDiffE,twiceWeighted,evenDensity,indicator_of_mem (show s∈Ici (2:ℝ) from hs.le)]
    have hs0 : s≠0 := by linarith
    simp only [Pi.pow_apply]
    field_simp
    ring

lemma primOdd_deriv {s : ℝ} (hs : 1<s) : HasDerivAt primOdd (massDiffO s) s := by
  have hp := ((((hasDerivAt_id' s).pow 2).sub_const 1).mul (upperDeficit_hasDerivAt hs))
  apply hp.congr_deriv
  rw [massDiffO,twiceWeighted,oddDensity,indicator_of_mem (show s∈Ici (1:ℝ) from hs.le)]
  have hs0 : s≠0 := by linarith
  dsimp [oddFactor]
  field_simp
  ring

lemma mass_primitives_limits : Tendsto primEven atTop (𝓝 0) ∧ Tendsto primOdd atTop (𝓝 0) := by
  have hg := Cost.gap_decay
  constructor
  · apply squeeze_zero' _ _ hg
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
      exact mul_nonneg (sq_nonneg s) (deficits_pos hs).1.le
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
      rw [primEven,←deficit_sum]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (deficits_pos hs).2.le) (sq_nonneg s)
  · apply squeeze_zero' _ _ hg
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
      exact mul_nonneg (by nlinarith) (deficits_pos hs).2.le
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
      obtain ⟨ha,hc⟩ := deficits_pos hs
      rw [primOdd,←deficit_sum]
      nlinarith [mul_nonneg (sq_nonneg s) ha.le]

theorem mass_even_formula : (∫ s,evenDensity s) = 1+(∫ s in Ioi 1,twiceWeighted lowerDeficit s) := by
  have h1 := twiceWeighted_integrable.1
  have h2 := evenDensity_integrable.integrableOn (s:=Ioi 1)
  have hi : IntegrableOn massDiffE (Ioi 1) := h1.sub h2
  have h12 : (1:ℝ)≤2 := by norm_num
  have hfirst := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f':=massDiffE) h12 primEven_cont.continuousOn (fun _ hs => primEven_deriv hs.2.ne)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le h12).mpr (hi.mono_set Ioc_subset_Ioi_self))
  have hlast := integral_Ioi_of_hasDerivAt_of_tendsto (primEven_cont.continuousOn 2 (by simp : (2:ℝ)∈Ici 2))
    (fun s (hs:s∈Ioi (2:ℝ)) => primEven_deriv (ne_of_gt hs))
    (hi.mono_set (Ioi_subset_Ioi h12)) mass_primitives_limits.1
  have h : (∫ s in Ioi 1,massDiffE s) = -1 := by
    have hsplit := intervalIntegral.integral_Ioi_sub_Ioi hi h12
    rw [show primEven 1 = 1 by norm_num [primEven,lower_initial (by norm_num : (1:ℝ)≤2)]] at hfirst
    linarith
  have hsupp : (∫ s in Ioi 1,evenDensity s)=∫ s,evenDensity s := by
    apply Cost.support_integral
    intro s hs
    have hlt : s<(2:ℝ) := hs.trans (by norm_num)
    exact indicator_of_notMem (show s∉Ici (2:ℝ) from not_le.mpr hlt) _
  unfold massDiffE at h
  rw [integral_sub h1 h2,hsupp] at h
  linarith

theorem mass_odd_formula : (∫ s,oddDensity s) = ∫ s in Ioi 1,twiceWeighted upperDeficit s := by
  have h1 := twiceWeighted_integrable.2
  have h2 := oddDensity_integrable.integrableOn (s:=Ioi 1)
  have hi : IntegrableOn massDiffO (Ioi 1) := h1.sub h2
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (primOdd_cont 1 (by simp))
    (fun s hs => primOdd_deriv hs) hi mass_primitives_limits.2
  have hsupp : (∫ s in Ioi 1,oddDensity s)=∫ s,oddDensity s := by
    apply Cost.support_integral
    intro s hs
    exact indicator_of_notMem (show s∉Ici (1:ℝ) from not_le.mpr hs) _
  unfold massDiffO at h
  rw [integral_sub h1 h2,hsupp,show primOdd 1=0 by norm_num [primOdd],sub_zero] at h
  linarith

theorem total_density_mass : (∫ s,evenDensity s)+(∫ s,oddDensity s)=1+4*(exp eulerMascheroniConstant)^2 := by
  rw [mass_even_formula,mass_odd_formula,add_assoc,←integral_add twiceWeighted_integrable.1 twiceWeighted_integrable.2]
  have eq : (fun s => twiceWeighted lowerDeficit s + twiceWeighted upperDeficit s)=twiceWeighted gap := by
    funext s
    rw [twiceWeighted,twiceWeighted,twiceWeighted,←deficit_sum]
    ring
  rw [eq,twiceWeighted_gap.2]

theorem state_mass_exact : (stateMeasure univ).toReal=1+4*(exp eulerMascheroniConstant)^2 := by
  rw [stateMeasure,Measure.add_apply,
    Measure.map_apply measurable_inl MeasurableSet.univ,Measure.map_apply measurable_inr MeasurableSet.univ]
  simp only [preimage_univ]
  rw [evenStateMeasure,oddStateMeasure,Measure.map_apply evenLift_measurable MeasurableSet.univ,
    Measure.map_apply oddLift_measurable MeasurableSet.univ]
  simp only [preimage_univ]
  rw [evenMeasure,oddMeasure,withDensity_apply _ MeasurableSet.univ,withDensity_apply _ MeasurableSet.univ]
  simp only [setLIntegral_univ]
  rw [←ofReal_integral_eq_lintegral_ofReal evenDensity_integrable (Eventually.of_forall evenDensity_nonneg),
    ←ofReal_integral_eq_lintegral_ofReal oddDensity_integrable (Eventually.of_forall oddDensity_nonneg),
    ←ENNReal.ofReal_add (integral_nonneg evenDensity_nonneg) (integral_nonneg oddDensity_nonneg),
    ENNReal.toReal_ofReal (add_nonneg (integral_nonneg evenDensity_nonneg) (integral_nonneg oddDensity_nonneg))]
  exact total_density_mass

theorem drift_exact : Eq1905CycleTilt.drift =
    (4*(exp eulerMascheroniConstant)^2-4*exp eulerMascheroniConstant-1)/(1+4*(exp eulerMascheroniConstant)^2) := by
  rw [Eq1905CycleTilt.drift,state_mass_exact,Cost.costMass_eq,meanCost]
  congr 1
  ring

/-- Exact closed-form critical reciprocal, matching manuscript (1904). -/
theorem drift_critical_reciprocal : Eq1905CycleTilt.drift =
    1 / (2*((4*(exp eulerMascheroniConstant)^2+1)/(2*(4*(exp eulerMascheroniConstant)^2-4*exp eulerMascheroniConstant-1)))) := by
  rw [drift_exact]
  have h : 0 < 4*(exp eulerMascheroniConstant)^2-4*exp eulerMascheroniConstant-1 := by
    rw [←show meanCost = 4*(exp eulerMascheroniConstant)^2-4*exp eulerMascheroniConstant-1 by unfold meanCost; ring]
    exact meanCost_pos
  have hk : 0 < 1+4*(exp eulerMascheroniConstant)^2 := by positivity
  field_simp [h.ne',hk.ne']; ring

open NumberTheoryLean.FinitePathMeasures Erdos970Dependency.MarkedVisits Eq1905Manuscript

def Cstar : ℝ :=
  (4*(exp eulerMascheroniConstant)^2+1)/(2*(4*(exp eulerMascheroniConstant)^2-4*exp eulerMascheroniConstant-1))

/-- Source (1905), now with the actual calibrated critical constant. -/
theorem equation1905_calibrated (ε : ℝ) (he : 0<ε) :
    ∃ c C : ℝ, 0<c ∧ 0≤C ∧ ∀ᶠ v : ℝ in atTop, ∀ past : RawHistory 0,
      let N := ⌈100*v⌉₊
      (rawExtension 0 N past (⋃ a : Finset.Iic N, ⋃ b : Finset.Iic N,
        badCostWindow a b (1/(2*Cstar)) (ε*v))).toReal ≤ C*Real.exp (-c*v) := by
  simpa only [drift_critical_reciprocal,Cstar] using equation1905_invariant_drift ε he

/-- Ready-to-use envelope for the global scale error budget, with actual
calibrated drift and no free initial-state or independence premise. -/
theorem equation1905_calibrated_q (ε : ℝ) (he : 0<ε) :
    ∀ᶠ v : ℝ in atTop, ∀ past : RawHistory 0,
      let N := ⌈100*v⌉₊
      (rawExtension 0 N past (⋃ a : Finset.Iic N, ⋃ b : Finset.Iic N,
        badCostWindow a b (1/(2*Cstar)) (ε*v))).toReal ≤ (v^15)⁻¹ := by
  simpa only [drift_critical_reciprocal,Cstar] using Eq1905FailureRate.manuscript_polynomial_failure ε he

end
end DotJac20261227.Eq1905Calibration
