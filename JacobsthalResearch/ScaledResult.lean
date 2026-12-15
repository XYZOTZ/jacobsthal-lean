import JacobsthalResearch.Semantics
import JacobsthalResearch.Normalization
import JacobsthalResearch.EulerUpper
import JacobsthalResearch.CostMass
import JacobsthalScale.Conclusions.SourceRootCompletion
import OAI.NumberTheory.Jacobsthal.Estimates.RootCutoffSurvivors

open Real Filter
open scoped Topology
open OAI.Erdos970 NumberTheoryLean
open ErdosInverseBoxHeight ErdosSourceReferenceMargin ErdosCorrectionLimit
open ReferenceSourceDecomposition SourceRootReference RootCutoffSurvivors
open SurvivorResidueShift Erdos970Dependency.InvariantCostBound
open ErdosBoundaryIntegral ErdosPositiveReference

namespace JacobsthalResearch.Scaled

section
variable [sc : Scale]

theorem uniform_error (hC₂ : 2 ≤ sc.C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, ∀ a : ℕ → ℕ,
      sourceB z ^ 2 * sourceReference (sourceW z) (sourceRootNode sc.a z) - ε ≤
        normalizedCount sc.C z (sourceW z) a := by
  filter_upwards [source_root_eventually_data, eventually_gt_atTop (1:ℝ),
    Erdos970Final.scaled_survivor_error hC₂ ε hε] with z hd hz he
  intro a
  have h := he (successorResidues a)
  dsimp only at h
  rw [root_count_eq_cutoff _ hd.2.2.2.1.le] at h
  rw [source_reference_root_polynomial _ _ hz hd.2.2.1]
  exact h

theorem scaled_critical (hC₂ : 2 ≤ sc.C) (h : sc.C < 2 - sc.a + 2*signedCoefficientI/costMass) :
    CriticalLower sc.C := by
  refine critical_of_normalized sc.hC sourceW rootW_tendsto
    (log_sourceW_div_log_tendsto.comp tendsto_log_atTop) _ ?_ (uniform_error hC₂)
  have ht := root_sourceReference_tendsto sc.a
  let l := exp eulerMascheroniConstant * ((2-sc.a-sc.C)+2*signedCoefficientI/costMass)
  have hl : 0 < l := mul_pos (exp_pos _) (by linarith)
  exact ⟨l/2, by positivity, ((tendsto_order.mp ht).1 (l/2) (show l/2 < l by linarith)).mono
    (fun _ hx => hx.le)⟩

end

theorem positive_margin :
    (103213:ℝ) / 50000 < 2 - 1 / 10000000 + 2*signedCoefficientI/costMass := by
  let sc : Scale := ⟨103213/50000, 1/10000000, by norm_num, by norm_num, by norm_num⟩
  have h : (3213:ℝ)/50000 + 1/10000000 < 2*signedCoefficientI/costMass := by
    apply (lt_div_iff₀ costMass_pos).mpr
    rw [Cost.costMass_eq]
    linarith only [EulerUpper.meanCost_upper, actual_I_gt_eleven_seventyfive]
  linarith

theorem critical_06426 : CriticalLower (103213/50000) := by
  let sc : Scale := ⟨103213/50000, 1/10000000, by norm_num, by norm_num, by norm_num⟩
  exact scaled_critical (by change (2:ℝ) ≤ 103213/50000; norm_num) positive_margin

/-- 旧分界 λ=2 下的独立中间结果。 -/
theorem jacobsthal_06426 :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k : ℕ in atTop,
      ∃ m : ℕ, Targets.IsJacobsthalBound k m ∧
        (m : ℝ) ≤ D * (k : ℝ) ^ 2 /
          ((log (k : ℝ)) ^ ((3213 / 50000 : ℚ) : ℝ) * log (log (k : ℝ)) ^ 2) := by
  have h := jacobsthal_of_critical (by norm_num) critical_06426
  rw [show (103213 / 50000 : ℝ) - 2 = ((3213 / 50000 : ℚ) : ℝ) by norm_num] at h
  exact h

theorem h_06426 :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k : ℕ in atTop,
      (h k : ℝ) ≤ D * (k : ℝ) ^ 2 /
        ((log (k : ℝ)) ^ ((3213 / 50000 : ℚ) : ℝ) * log (log (k : ℝ)) ^ 2) := by
  obtain ⟨D,hD,hb⟩ := jacobsthal_06426
  refine ⟨D,hD,?_⟩
  filter_upwards [hb] with k hk
  obtain ⟨m,hm,hle⟩ := hk
  exact (Nat.cast_le.mpr ((bound_iff_h_le k m).mp hm)).trans hle

end JacobsthalResearch.Scaled
