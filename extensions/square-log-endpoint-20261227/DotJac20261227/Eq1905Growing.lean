import OAI.NumberTheory.Jacobsthal.Partitions.CommonCellSum
import DotJac20261227.Eq1905RawCycle

/-! Eliminate unbounded starting ratios from the one-sided speed estimate
(1905) directly on the actual accumulated-cost transition kernel. Above the
fixed compact cutoff the next accepted transition can never increase the
centered cost. This is a source support argument, not a mixing assumption. -/
namespace DotJac20261227.Eq1905Growing
open Filter Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal
open OAI.Erdos970
open NumberTheoryLean.FinitePathGeometry NumberTheoryLean.FinitePathMeasures
open NumberTheoryLean.ActualSupportIntervals NumberTheoryLean.LowStateHorizon
open Erdos970Dependency.MarkedVisits
noncomputable section

/-- A finite-horizon terminal cost deviation, measured from the given root. -/
def upperDeviation (z : CostState) (μ slack : ℝ) (n : ℕ) : Set CostState :=
  {y | z.2 + μ * (n:ℝ) + slack < y.2}

lemma upperDeviation_measurable (z : CostState) (μ slack : ℝ) (n : ℕ) :
    MeasurableSet (upperDeviation z μ slack n) :=
  measurableSet_lt measurable_const measurable_snd

lemma minRatio_lower (i : Side) (s : ℝ) : s - 1 ≤ minRatio i s := by
  cases i with
  | even => exact le_rfl
  | odd => exact le_max_right _ _

/-- For a large parent even the *destination* is large, since the ratio
can decrease by at most one. Thus the actual clock rises by at most μ. -/
theorem high_source_cost_le {μ : ℝ} (hμ : 0 < μ) (z : CostState)
    (hl : 1 + μ⁻¹ ≤ stateRatio z.1) :
    ∀ᵐ y ∂costKernel z, y.2 ≤ z.2 + μ := by
  filter_upwards [costKernel_lower_support z, costKernel_time_update z] with y hy htime
  have hinv : μ⁻¹ ≤ stateRatio y.1 := by
    have hm := minRatio_lower (stateSide z.1) (stateRatio z.1)
    linarith
  have hpos : 0 < stateRatio y.1 := lt_of_lt_of_le (inv_pos.mpr hμ) hinv
  have hi : 1 / stateRatio y.1 ≤ μ := by
    simpa only [one_div, inv_inv] using (one_div_le_one_div_of_le (inv_pos.mpr hμ) hinv)
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / stateRatio y.1 by positivity)
  rw [htime]
  unfold cost
  linarith

/-- Uniform over *all* starting states and all horizons up to N at the very
same tail bound as the compact starts; no quantile coupling, penalty factor,
extra entrance-time hypothesis, or loss of drift. -/
theorem uniform_from_compact (μ slack : ℝ) (N : ℕ) (B : ℝ≥0∞)
    (hμ : 0 < μ) (hslack : 0 ≤ slack)
    (hcompact : ∀ n ≤ N, ∀ z : CostState, stateRatio z.1 ≤ 1 + μ⁻¹ →
      (costKernel ^ n) z (upperDeviation z μ slack n) ≤ B) :
    ∀ n ≤ N, ∀ z : CostState, (costKernel ^ n) z (upperDeviation z μ slack n) ≤ B := by
  intro n
  induction n with
  | zero =>
    intro hn z
    have hnot : z ∉ upperDeviation z μ slack 0 := by
      simpa [upperDeviation] using hslack
    simp only [pow_zero]
    change Kernel.id z (upperDeviation z μ slack 0) ≤ B
    rw [Kernel.id_apply, Measure.dirac_apply' _ (upperDeviation_measurable ..)]
    simp [hnot]
  | succ n ih =>
    intro hn z
    by_cases hsmall : stateRatio z.1 ≤ 1 + μ⁻¹
    · exact hcompact (n+1) hn z hsmall
    have hlarge := high_source_cost_le hμ z (le_of_not_ge hsmall)
    have hpow : costKernel ^ (n+1) = (costKernel ^ n) ∘ₖ costKernel := pow_succ _ _
    rw [hpow, Kernel.comp_apply' _ _ _ (upperDeviation_measurable ..)]
    calc
      _ ≤ ∫⁻ _y, B ∂costKernel z := by
        apply lintegral_mono_ae
        filter_upwards [hlarge] with y hy
        apply le_trans (measure_mono ?_) (ih (Nat.le_trans (Nat.le_succ n) hn) y)
        intro q hq
        change z.2 + μ * ((n+1:ℕ):ℝ) + slack < q.2 at hq
        change y.2 + μ * (n:ℝ) + slack < q.2
        push_cast at hq
        nlinarith
      _ = B := by simp

end
end DotJac20261227.Eq1905Growing
