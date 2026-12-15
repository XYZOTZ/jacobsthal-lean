import JacobsthalResearch.Semantics
import JacobsthalResearch.Normalization
import JacobsthalResearch.Coverage
import JacobsthalResearch.ReferenceExpansion
import JacobsthalResearch.FixedGate
import JacobsthalShift.Conclusions.SourceRootCompletion
import JacobsthalShift.Estimates.RootCutoffSurvivors

open Real Filter
open scoped Topology JacobsthalResearch.Fixed
open OAI.Erdos970 NumberTheoryLean
open ErdosInverseBoxHeight ErdosSourceReferenceMargin ErdosCorrectionLimit
open PrimeHistories PrimeBinMembership LogarithmicBinPartition ReferenceSourcePrimeSets
open ReferenceLocalResidual SourceRootReference RootCutoffSurvivors SurvivorResidueShift

namespace JacobsthalResearch
namespace Shifted
noncomputable section
open Occupation

def doubled (z : Node) : Node :=
  ⟨z.side, z.ratio, 2*z.gap, 2*z.cutoff, z.closed⟩

theorem doubled_consistent {z : Node} (h : Consistent z) : Consistent (doubled z) := by
  change 2*z.cutoff = 2*z.gap/z.ratio
  rw [show z.cutoff = z.gap/z.ratio from h, mul_div_assoc]

variable [sc : Scale]

theorem root_family (a : ℝ) :
    Family atTop (fun t => √(sourceW t)) (fun t => doubled (sourceRootNode a t)) 6 := by
  refine ⟨by norm_num, tendsto_sqrt_atTop.comp rootW_tendsto,
    rootB_tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2), ?_⟩
  filter_upwards [actual_root_eventually a, rootW_tendsto.eventually_ge_atTop 2] with t ht hw
  obtain ⟨hb,hw1,hcomp,hl,hu,_,hc⟩ := ht
  refine ⟨?_,rfl,hl,hu,doubled_consistent hc⟩
  change log (2 * sourceB t) ≤ 6 * log (√(sourceW t))
  rw [log_mul (by norm_num) hb.ne', log_sqrt (by linarith)]
  linarith [log_le_log (by norm_num : (0:ℝ) < 2) hw]

def mainTerm (a t : ℝ) : ℝ :=
  sourceB t ^ 2 * polynomial (sourceW t) (sourcePrimeSet (sourceW t) t)
    (sourceRootNode a t).side (sourceRootNode a t).gap

theorem error_at_root (a t : ℝ) (ht : 1 < t) (hw : 1 < sourceW t) :
    referenceError (√(sourceW t)) (doubled (sourceRootNode a t)) =
      mainTerm a t - sourceB t ^ 2 * nodeBenchmark (sourceW t) (sourceRootNode a t) := by
  rw [referenceError, sq_sqrt (by linarith)]
  simp only [doubled, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), mul_sub]
  unfold mainTerm nodeBenchmark
  rw [← source_primes_eq_root_set ht hw]
  rfl

theorem main_limit (a : ℝ) :
    Tendsto (mainTerm a) atTop
      (𝓝 (exp eulerMascheroniConstant * (coefficient (2219/1000) - a - sc.C))) := by
  have h := (root_family a).reference_limit (actual_root_ratio_tendsto a)
  have ht := h.add (root_nodeBenchmark_tendsto a)
  have he : exp eulerMascheroniConstant * (Gate.u * boundaryI Gate.u / meanCost) +
      ((2219/1000) - a - sc.C) * exp eulerMascheroniConstant =
      exp eulerMascheroniConstant * (coefficient (2219/1000) - a - sc.C) := by
    change exp eulerMascheroniConstant * ((2219/1000) * boundaryI (2219/1000) / meanCost)
      + ((2219/1000) - a - sc.C) * exp eulerMascheroniConstant = _
    unfold coefficient
    ring
  rw [he] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ), rootW_tendsto.eventually_gt_atTop 1] with t hz hw
  rw [error_at_root a t hz hw, sub_add_cancel]

theorem uniform_error (hC : 2 ≤ sc.C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, ∀ a : ℕ → ℕ, mainTerm sc.a z - ε ≤ normalizedCount sc.C z (sourceW z) a := by
  filter_upwards [source_root_eventually_data, Erdos970Final.scaled_survivor_error hC ε hε]
    with z hd he
  intro a
  have h := he (successorResidues a)
  dsimp only at h
  rw [root_count_eq_cutoff _ hd.2.2.2.1.le] at h
  exact h

theorem critical (hC : 2 ≤ sc.C) (h : sc.C < coefficient (2219/1000) - sc.a) :
    CriticalLower sc.C := by
  refine critical_of_normalized sc.hC sourceW rootW_tendsto
    (log_sourceW_div_log_tendsto.comp tendsto_log_atTop) _ ?_ (uniform_error hC)
  let L := exp eulerMascheroniConstant * (coefficient (2219/1000) - sc.a - sc.C)
  have hl : 0 < L := mul_pos (exp_pos _) (sub_pos.mpr h)
  exact ⟨L/2, by positivity, ((tendsto_order.mp (main_limit sc.a)).1 (L/2)
    (show L/2 < L by linarith)).mono (fun _ hx => hx.le)⟩

end
end Shifted

theorem critical_217535 : CriticalLower (43507/20000) := by
  let sc : Scale := ⟨43507/20000, 1/10000000, by norm_num, by norm_num, by norm_num⟩
  exact Shifted.critical (by change (2:ℝ) ≤ 43507/20000; norm_num) fixed_margin

/-- 第 149 节式 (1676)，用上游的区间上界定义。 -/
theorem improved_jacobsthal : ImprovedJacobsthal :=
  improved_of_critical critical_217535

/-- 同一命题，用至多 k 个不同素因子的正整数上的最大值表述。 -/
theorem h_017535 :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k : ℕ in atTop,
      (h k : ℝ) ≤ D * (k : ℝ) ^ 2 /
        ((log (k : ℝ)) ^ ((3507 / 20000 : ℚ) : ℝ) * log (log (k : ℝ)) ^ 2) :=
  improved_iff_h.mp improved_jacobsthal

/-- 第 149 节式 (1677)，任意整数起点和任意一组整数余数。 -/
theorem coverage_217535 :
    ∀ᶠ z : ℝ in atTop, ∀ (a : ℕ → ℤ) (b : ℤ) (H : ℕ),
      Covered z a b H → (H : ℝ) < z ^ 2 / (log z) ^ ((43507 / 20000 : ℚ) : ℝ) := by
  rw [show ((43507 / 20000 : ℚ) : ℝ) = (43507 / 20000 : ℝ) by norm_num]
  exact cover_length_lt (by norm_num) critical_217535

end JacobsthalResearch
