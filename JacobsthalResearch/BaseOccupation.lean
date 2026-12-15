import JacobsthalResearch.BaseRadial
import JacobsthalResearch.Occupation

open Real Filter Set MeasureTheory
open scoped Topology ENNReal
open OAI.Erdos970 NumberTheoryLean
open FinitePathGeometry FinitePathMeasures PrimeHistories PrimeBinMembership
open PrimeOccupationDensity OccupationDensityIntegral InvariantInverseWeights
open CompactLogOccupationTest NormalizedOccupationLimit
open ErdosCorrectionLimit ErdosCorrectionOccupation ErdosContinuousAnomaly
open Erdos970Dependency.StateKernelInvariance Erdos970Dependency.OrdinaryKernelInvariance
open Erdos970Dependency.InvariantDensities Erdos970Dependency.InvariantCostBound
open ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.PrimePrefixTail

namespace JacobsthalResearch.Occupation
noncomputable section
attribute [local instance] Classical.propDecidable
open BuchstabBridge ReferenceBenchmarkDecay NormalizedDeficits

def baseTest (i : Side) (x : ℝ × ℝ) := basePayoff i x.1

theorem baseTest_cont (i : Side) : Continuous (baseTest i) :=
  (base_cont i).comp continuous_fst

theorem base_integrable : Integrable (rawTest baseTest) (limitingMeasure 2) := by
  have hm := rawTest_measurable baseTest_cont
  have hd := ENNReal.measurable_ofReal.comp (density_measurable 2)
  have ht : ∀ᵐ x ∂baseMeasure, ENNReal.ofReal (density 2 x)<∞ :=
    Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  apply (integrable_withDensity_iff_integrable_smul' hd ht).mpr
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (density_nonneg 2 _), smul_eq_mul]
  apply ((densityEnvelope_integrable (by norm_num : (0:ℝ)<1/2)).const_mul (sieveA*exp 3)).mono'
    ((density_measurable 2).mul hm).aestronglyMeasurable
  filter_upwards with x
  change ‖density 2 x * basePayoff (stateSide x.2) (exp x.1)‖ ≤ sieveA*exp 3*densityEnvelope (1/2) x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (density_nonneg 2 x)]
  apply (mul_le_mul_of_nonneg_left (base_exp _ _) (density_nonneg 2 x)).trans_eq
  unfold densityEnvelope
  ring

theorem base_section (r : ℝ) (hr : 0 < r) :
    r^2 / costMass * angular baseTest r =
      ((if 4 < r then r * evenPart r else 0) +
       (if 2 < r then r * oddPart r else 0)) / costMass := by
  have he : (∫ s : ℝ in Ico 2 (r/2), baseTest .even (r,s)) =
      (∫ _s : ℝ in Ico 2 (r/2), 1) * basePayoff .even r := by
    rw [← integral_mul_const]
    simp only [baseTest, one_mul]
  have ho : (∫ s : ℝ in Ico 1 (r/2), oddFactor s * baseTest .odd (r,s)) =
      (∫ s : ℝ in Ico 1 (r/2), oddFactor s) * basePayoff .odd r := by
    rw [← integral_mul_const]
    rfl
  rw [angular, he, ho, even_cutoff_length, odd_cutoff_length]
  have h4 : (2:ℝ) < r/2 ↔ 4 < r := by constructor <;> intro h <;> linarith
  have h2 : (1:ℝ) < r/2 ↔ 2 < r := by constructor <;> intro h <;> linarith
  simp only [h4,h2,evenPart,oddPart]
  split_ifs <;> field_simp <;> ring

theorem base_average : average baseTest = 4 * (8/3) / costMass := by
  obtain ⟨hi,hj,hv⟩ := base_integrals
  have e := exp_cutoff_integral (by norm_num : (0:ℝ)<4) evenPart
  have o := exp_cutoff_integral (by norm_num : (0:ℝ)<2) oddPart
  rw [average_radial (rawTest_measurable baseTest_cont) base_integrable]
  simp_rw [base_section _ (exp_pos _)]
  rw [integral_div, integral_add (e.2.mpr hi) (o.2.mpr hj), e.1, o.1, hv]

theorem base_limit :
    Tendsto (fun K : ℝ => average (clip K baseTest)) atTop (𝓝 (4 * (8/3) / costMass)) := by
  rw [← base_average]
  exact clip_average baseTest_cont base_integrable

theorem base_summed {v : ℝ} {z : Node} (hB : 4 ≤ z.cutoff) (hi : z.side = .even)
    (hl : 199/100 ≤ z.ratio) (hu : z.ratio ≤ 23/10) (hc : Consistent z) :
    signedSum v z baseReward = total baseTest v z := by
  unfold signedSum total
  apply Finset.sum_congr rfl
  intro ps hp
  have hpA : ActualPrimeHigh.uncappedAllowed v 2 z ps := (Finset.mem_filter.mp hp).2
  have hr := ActualBoundaryDomain.boundary_gap_ge_two
    (ActualBoundaryDomain.source_boundary_domain hB le_rfl z hi hl hu hc rfl hpA)
  rw [source_parity_sign v z hi]
  unfold baseTest baseReward
  cases (terminal v z ps).side <;> simp only [sideSign, basePayoff, benchmark,
    lowerDeficit, upperDeficit, max_eq_right (by linarith : 1 ≤ (terminal v z ps).gap / 2)]
    <;> ring

theorem clip_base_le (K v : ℝ) (z : Node) :
    total (clip K baseTest) v z ≤ total baseTest v z := by
  unfold total
  apply Finset.sum_le_sum
  intro ps _
  refine mul_le_mul_of_nonneg_left ?_ (prefixWeight_nonneg _)
  exact mul_le_of_le_one_left (base_pos _ _).le ((compactCutoff_spec K).2.1 _).2

end
end JacobsthalResearch.Occupation
