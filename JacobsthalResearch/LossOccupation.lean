import JacobsthalResearch.LossApprox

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

theorem limit_on_strip {u σ r s : ℝ} (hu : u < 3) (hs : 2 ≤ s) (hr : s < r/2)
    (hne : s ≠ (r/2)/(r/2-u)) :
    limitTest u σ .even (r,s) = σ * stripValue u (r/2) s := by
  have h0 : 0 < s := by linarith
  have h1 : 1 < r/2/s := (one_lt_div h0).mpr hr
  have hidx : index (r,s) = r/2/s := by rw [index, max_eq_right (show 1 ≤ s by linarith)]
  have hd : distance u (r,s) = r/2 - r/2/s - u := by rw [distance, hidx]
  have hne' : r/2 - r/2/s ≠ u := by
    intro heq
    apply hne
    have hh : r/2/s = r/2-u := by linarith
    have hp : 0 < r/2-u := by linarith
    rw [eq_div_iff hp.ne', ← hh]
    field_simp
  rw [limitTest, clip, ite_eq_left rfl, envelopeLimit, hd, stripValue]
  rcases lt_or_gt_of_ne hne' with h|h
  · have h2 : r/2/s ≤ r/2/2 := by
      have hp : 0 < r/2 := by linarith
      gcongr
    have h3 : r/2/s ≤ 3 := by linarith
    have hc := (compactCutoff_spec 12).2.2.1 r s (by linarith) (by linarith) h0.le (by linarith)
    rw [hc, one_mul, ite_eq_left (sub_neg.mpr h), ite_eq_left h.le, amount, hidx, max_eq_right h1.le,
      min_eq_right h3]
  · rw [ite_eq_right (not_lt_of_ge (sub_nonneg.mpr h.le)), ite_eq_left (sub_pos.mpr h), ite_eq_right h.not_ge,
      mul_zero, mul_zero]

theorem loss_angular {u : ℝ} (hu : u < 3) (σ r : ℝ) :
    angular (limitTest u σ) r = σ * stripSection u (r/2) := by
  have ho : ∀ t : ℝ, oddFactor t * limitTest u σ .odd (r,t) = 0 := by
    intro t
    simp [limitTest,clip]
  unfold angular stripSection
  simp_rw [ho]
  rw [integral_zero, add_zero, ← integral_const_mul]
  apply integral_congr_ae
  have hn : ∀ᵐ s : ℝ ∂volume, s ≠ (r/2)/(r/2-u) := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_mem measurableSet_Ico, ae_restrict_of_ae hn] with s hs hn'
  exact limit_on_strip hu hs.1 hs.2 hn'

theorem loss_average {u σ : ℝ} (hu : 2 ≤ u) (hu' : u < 3) (hs : |σ| ≤ 1) :
    average (limitTest u σ) = σ * (4 * boundaryLoss u) / costMass := by
  rw [average_radial (raw_limit_measurable u σ) (limit_integrable hs u)]
  have hf : (fun v : ℝ => (exp v)^2 / costMass * angular (limitTest u σ) (exp v)) =
      (fun v => σ * (if 4 < exp v then exp v * (exp v * stripSection u (exp v/2)) else 0)
        / costMass) := by
    ext v
    rw [loss_angular hu']
    split_ifs with h
    · ring
    · have hz : stripSection u (exp v/2) = 0 := by
        rw [stripSection, Ico_eq_empty_of_le (show exp v/2 ≤ 2 by linarith)]
        simp
      rw [hz]
      ring
  have he := (exp_cutoff_integral (by norm_num : (0:ℝ)<4)
    (fun r => r * stripSection u (r/2))).1
  rw [hf, integral_div, integral_const_mul, he, strip_integral hu]

theorem upper_average {u σ : ℝ} (hu : 2 ≤ u) (hu' : u < 3) (hs : |σ| ≤ 1) :
    Tendsto (fun K : ℝ => average (upperTest u σ K)) atTop
      (𝓝 (σ * (4 * boundaryLoss u) / costMass)) := by
  rw [← loss_average hu hu' hs]
  exact upper_integral hs u

end
end JacobsthalResearch.Occupation
