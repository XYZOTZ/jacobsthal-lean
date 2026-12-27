import DotJac20261227.DayLossScale170

open Filter Real JacobsthalQueue.FinalBridge226
open scoped Topology
namespace DotJac20261227.DayLogMiss170
open DotJac20261227.DayLossScale170 DotJac20261227.DayRoot170
noncomputable section

/-- The two terminal losses of (1896)--(1897) give the first and
second terms of this budget (see TerminalLoss226.terminal_loss_normalized).
The remaining large-R, stopping and exceptional losses must be supplied as
an actual uniform envelope; this theorem does not assume path independence. -/
theorem normalized_from_logarithmic_miss {L q extra : ℝ→ℝ} {C K : ℝ}
    (hL : ∀ᶠ z : ℝ in atTop,0≤L z ∧
      L z*(rootWindow z)^2 ≤ 2*C/(log (log z))^5+
        K*(q z*(log (log z))^15)+extra z)
    (hq : Tendsto (fun z=>q z*(log (log z))^14) atTop (𝓝 0))
    (he : Tendsto (fun z=>extra z/log (log z)) atTop (𝓝 0)) :
    Tendsto (fun z=>L z*(rootWindow z)^2/log (log z)) atTop (𝓝 0) := by
  have hv := tendsto_log_atTop.comp tendsto_log_atTop
  have hv6 : Tendsto (fun z : ℝ=>(log (log z))^6) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 6≠0)).comp hv
  have hinv := tendsto_inv_atTop_zero.comp hv6
  have major := ((hinv.const_mul (2*C)).add (hq.const_mul K)).add he
  simp only [mul_zero,zero_add] at major
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds major
  · filter_upwards [hL,hv.eventually_gt_atTop 0] with z hz hp
    exact div_nonneg (mul_nonneg hz.1 (sq_nonneg _)) hp.le
  · filter_upwards [hL,hv.eventually_gt_atTop 0] with z hz hp
    change 0 < log (log z) at hp
    have h := div_le_div_of_nonneg_right hz.2 hp.le
    refine h.trans_eq ?_
    change (2*C/(log (log z))^5+K*(q z*(log (log z))^15)+extra z)/log (log z)=
      2*C*((log (log z))^6)⁻¹+K*(q z*(log (log z))^14)+extra z/log (log z)
    field_simp [hp.ne']

/-- Concrete sufficient example: q=O(v^-15), much weaker than w^-c. -/
theorem bounded_miss_suffices {q : ℝ→ℝ} {A : ℝ}
    (h : ∀ᶠ z : ℝ in atTop,0≤q z ∧ q z*(log (log z))^15≤A) :
    Tendsto (fun z=>q z*(log (log z))^14) atTop (𝓝 0) := by
  have hv := tendsto_log_atTop.comp tendsto_log_atTop
  have ht := (tendsto_inv_atTop_zero.comp hv).const_mul A
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [h] with z hz
    exact mul_nonneg hz.1 (by positivity)
  · filter_upwards [h,hv.eventually_gt_atTop 0] with z hz hp
    change 0<log (log z) at hp
    change q z*(log (log z))^14≤A*(log (log z))⁻¹
    rw [←div_eq_mul_inv]
    apply (le_div_iff₀ hp).mpr
    convert hz.2 using 1
    ring

end
end DotJac20261227.DayLogMiss170
