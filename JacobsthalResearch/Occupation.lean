import JacobsthalShift.Analysis.ContinuousCorrectionLimit
import JacobsthalResearch.Terminal

open Real Filter Set MeasureTheory
open scoped Topology ENNReal
open OAI.Erdos970 NumberTheoryLean
open FinitePathGeometry FinitePathMeasures PrimeHistories PrimeBinMembership
open TransitionKernels OccupationBoundaries
open PrimeOccupationDensity OccupationDensityIntegral InvariantInverseWeights
open CompactLogOccupationTest NormalizedOccupationLimit
open ErdosCorrectionLimit ErdosCorrectionOccupation ErdosContinuousAnomaly
open Erdos970Dependency.StateKernelInvariance Erdos970Dependency.OrdinaryKernelInvariance
open Erdos970Dependency.InvariantDensities Erdos970Dependency.InvariantCostBound
open ErdosPrimeInputs.PrimePrefixMass

namespace JacobsthalResearch.Occupation
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev Payoff := Side → ℝ × ℝ → ℝ

def average (H : Payoff) : ℝ := ∫ x, rawTest H x ∂limitingMeasure 2

def angular (H : Payoff) (r : ℝ) :=
  (∫ s in Ico (2:ℝ) (r/2), H .even (r,s)) +
  (∫ s in Ico (1:ℝ) (r/2), oddFactor s * H .odd (r,s))

def factor (H : Payoff) (u : ℝ) (s : State) :=
  if stateRatio s < exp u/2 then (exp u)^2/costMass * rawTest H (u,s) else 0

theorem factor_eq (H : Payoff) (u : ℝ) (s : State) :
    density 2 (u,s) * rawTest H (u,s) = factor H u s / stateWeight s := by
  unfold density factor
  split_ifs <;> ring

theorem factor_integral {H : Payoff} (hm : Measurable (rawTest H)) {u : ℝ}
    (hi : Integrable (fun s => density 2 (u,s) * rawTest H (u,s)) stateMeasure) :
    (∫ s : State, density 2 (u,s) * rawTest H (u,s) ∂stateMeasure) =
      (exp u)^2 / costMass * angular H (exp u) := by
  have hm' : Measurable (factor H u) := Measurable.ite
    (measurableSet_lt stateRatio_measurable measurable_const)
    (measurable_const.mul (hm.comp (measurable_const.prodMk measurable_id))) measurable_const
  simp_rw [factor_eq] at hi ⊢
  rw [state_inverse_integral hm' hi]
  let r := exp u
  have he : ∀ t ∈ Ici (2:ℝ), factor H u (.inl (evenLift t)) =
      (Iio (r/2)).indicator (fun s => r^2/costMass * H .even (r,s)) t := by
    intro t ht
    have hl : stateRatio (.inl (evenLift t)) = t := max_eq_right (by linarith [show 2 ≤ t from ht])
    simp only [factor, rawTest, hl, stateSide, Sum.elim_inl, indicator_apply, mem_Iio, r]
  have ho : ∀ t ∈ Ici (1:ℝ), oddFactor t * factor H u (.inr (oddLift t)) =
      (Iio (r/2)).indicator (fun s => r^2/costMass * (oddFactor s * H .odd (r,s))) t := by
    intro t ht
    have hl : stateRatio (.inr (oddLift t)) = t := max_eq_right (by linarith [show 1 ≤ t from ht])
    simp only [factor, rawTest, hl, stateSide, Sum.elim_inr, indicator_apply, mem_Iio, r]
    split_ifs <;> ring
  rw [setIntegral_congr_fun measurableSet_Ici he, setIntegral_congr_fun measurableSet_Ici ho,
    setIntegral_indicator measurableSet_Iio, setIntegral_indicator measurableSet_Iio,
    Ici_inter_Iio, Ici_inter_Iio, integral_const_mul, integral_const_mul, ← mul_add]
  rfl

theorem average_radial {H : Payoff} (hm : Measurable (rawTest H))
    (hi : Integrable (rawTest H) (limitingMeasure 2)) :
    average H = ∫ u : ℝ, (exp u)^2 / costMass * angular H (exp u) := by
  have hd : Measurable (fun x => ENNReal.ofReal (density 2 x)) := ENNReal.measurable_ofReal.comp (density_measurable 2)
  have ht : ∀ᵐ x ∂baseMeasure, ENNReal.ofReal (density 2 x)<∞ :=
    Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have h := (integrable_withDensity_iff_integrable_smul' hd ht).mp hi
  unfold average limitingMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hd ht]
  simp only [ENNReal.toReal_ofReal (density_nonneg 2 _), smul_eq_mul] at h ⊢
  unfold baseMeasure at h ⊢
  rw [integral_prod _ h]
  apply integral_congr_ae
  filter_upwards [h.prod_right_ae] with u hu
  exact factor_integral hm hu

def total (H : Payoff) (w : ℝ) (z : Node) :=
  ∑ ps ∈ ActualPrimeHigh.uncappedPrefixes w 2 z, prefixWeight ps *
    H (terminal w z ps).side ((terminal w z ps).gap, (terminal w z ps).ratio)

def norm (z : Node) := z.gap^2 / weight z.side z.ratio

structure Compact (H : Payoff) : Prop where
  cont : ∀ i, Continuous (H i)
  compact : ∀ i, HasCompactSupport (H i)
  support : ∃ b : ℝ, 0 < b ∧ ∀ i r s, r < 1 ∨ b < r → H i (r,s) = 0

theorem Compact.integrable {H : Payoff} (h : Compact H) :
    Integrable (rawTest H) (limitingMeasure 2) := by
  obtain ⟨b,hb,hs⟩ := h.support
  exact (continuous_test_density h.cont h.compact (by norm_num : (0:ℝ)<1) hb
    (by norm_num : (0:ℝ)<2) hs).1

theorem Compact.limit {H : Payoff} (h : Compact H) (d ε : ℝ) (hd : 0 < d) (hε : 0 < ε) :
    ∃ B₀ v₀ : ℝ, 0 < B₀ ∧ 1 < v₀ ∧ ∀ B v : ℝ, B₀ ≤ B → v₀ ≤ v →
      log B ≤ d * log v → ∀ z : Node, z.side = .even → 199/100 ≤ z.ratio →
        z.ratio ≤ 23/10 → Consistent z → z.cutoff = B →
        |norm z * total H v z - average H| ≤ ε := by
  obtain ⟨b,hb,hs⟩ := h.support
  have he := (continuous_test_density h.cont h.compact (by norm_num : (0:ℝ)<1) hb
    (by norm_num : (0:ℝ)<2) hs).2
  rw [average, he]
  exact OriginalPrimeOccupationLimit.literal_original_prime_occupation h.cont h.compact
    (by norm_num : (0:ℝ)<1) hb (by norm_num : (1:ℝ)≤2) hs d ε hd hε

def clip (K : ℝ) (H : Payoff) (i : Side) (x : ℝ × ℝ) := compactCutoff K x * H i x

theorem clip_compact {K : ℝ} (hK : 0 < K) {H : Payoff} (hc : ∀ i, Continuous (H i)) :
    Compact (clip K H) := by
  refine ⟨fun i => (compactCutoff K).continuous.mul (hc i),
    fun i => (compactCutoff_spec K).1.mul_right, K+1, by positivity, ?_⟩
  intro i r s h
  rw [clip, (compactCutoff_spec K).2.2.2 _ _ h, zero_mul]

theorem clip_average {H : Payoff} (hc : ∀ i, Continuous (H i))
    (hi : Integrable (rawTest H) (limitingMeasure 2)) :
    Tendsto (fun K : ℝ => average (clip K H)) atTop (𝓝 (average H)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖rawTest H x‖)
  · exact Eventually.of_forall (fun K => (rawTest_measurable
      (H := clip K H) (fun i => (compactCutoff K).continuous.mul (hc i))).aestronglyMeasurable)
  · filter_upwards with K
    filter_upwards with x
    have h := (compactCutoff_spec K).2.1 (exp x.1,stateRatio x.2)
    change ‖compactCutoff K (exp x.1,stateRatio x.2) * rawTest H x‖ ≤ ‖rawTest H x‖
    rw [norm_mul,Real.norm_of_nonneg h.1]
    exact mul_le_of_le_one_left (norm_nonneg _) h.2
  · exact hi.norm
  · filter_upwards [limiting_gap_ge_two] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (max (exp x.1) (stateRatio x.2))] with K hK
    change rawTest H x = compactCutoff K (exp x.1,stateRatio x.2) * rawTest H x
    rw [(compactCutoff_spec K).2.2.1 _ _ hx ((le_max_left _ _).trans hK)
      (stateRatio_pos _).le ((le_max_right _ _).trans hK), one_mul]

end
end JacobsthalResearch.Occupation
