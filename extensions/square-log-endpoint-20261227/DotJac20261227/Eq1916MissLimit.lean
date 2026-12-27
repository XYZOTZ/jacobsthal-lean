import DotJac20261227.Eq1916Scales
namespace DotJac20261227.Eq1916MissLimit
open Filter Real
open scoped Topology
noncomputable section

/-- Any fixed power saving in actual (1916) dominates every fixed
logarithmic loss in the terminal comparison. -/
theorem miss_log_power_zero {ε:ℝ} (hε:0<ε) (m:ℕ) :
    Tendsto (fun w:ℝ=>w^(-ε)*(Real.log w)^m) atTop (𝓝 0) := by
  have h:=(isLittleO_log_rpow_rpow_atTop (m:ℝ) hε).tendsto_div_nhds_zero
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with w hw
  change Real.log w^(m:ℝ)/w^ε=w^(-ε)*(Real.log w)^m
  rw [Real.rpow_natCast,Real.rpow_neg hw.le,div_eq_mul_inv,mul_comm]

theorem source_miss_log_power_zero {ε:ℝ} (hε:0<ε) (m:ℕ) :
    Tendsto (fun z:ℝ=>(Real.log z)^(-ε)*(Real.log (Real.log z))^m) atTop (𝓝 0) := by
  simpa only [Function.comp_def] using
    (miss_log_power_zero hε m).comp Real.tendsto_log_atTop

theorem source_miss_log14 {ε:ℝ} (hε:0<ε) :
    Tendsto (fun z:ℝ=>(Real.log z)^(-ε)*(Real.log (Real.log z))^14) atTop (𝓝 0) :=
  source_miss_log_power_zero hε 14

/-- A true nonnegative normalized missed mass uniformly bounded by
(log z)^-ε satisfies the exact DayLogMiss170 q·v^14 → 0 input. -/
theorem dominated_source_miss_log14 {ε:ℝ} (hε:0<ε) {q:ℝ → ℝ}
    (hq:∀ᶠ z:ℝ in atTop,0 ≤ q z ∧ q z ≤ (Real.log z)^(-ε)) :
    Tendsto (fun z:ℝ=>q z*(Real.log (Real.log z))^14) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (source_miss_log14 hε)
  · filter_upwards [hq] with z hz
    exact mul_nonneg hz.1 (by positivity)
  · filter_upwards [hq] with z hz
    exact mul_le_mul_of_nonneg_right hz.2 (by positivity)

end
end DotJac20261227.Eq1916MissLimit
