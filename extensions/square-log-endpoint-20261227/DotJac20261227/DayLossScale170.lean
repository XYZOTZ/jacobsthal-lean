import DotJac20261227.DayRoot170

open Filter Real JacobsthalQueue.FinalBridge226
open scoped Topology
namespace DotJac20261227.DayLossScale170
open DotJac20261227.DayRoot170
noncomputable section

/-- The paper's retained-prime scale and initial length window (1884). -/
def retained (z : ℝ) := log z / (log (log z))^12
def rootWindow (z : ℝ) := log z / log (log z)

theorem retained_tends_infty : Tendsto retained atTop atTop := by
  have h := (tendsto_exp_div_pow_atTop 12).comp (tendsto_log_atTop.comp tendsto_log_atTop)
  apply h.congr'
  filter_upwards [rate_pos] with z hz
  change exp (log (log z)) / (log (log z))^12 = _
  rw [exp_log hz.2.2]
  rfl


theorem actual_V_tends_zero : Tendsto V atTop (𝓝 0) := by
  have h := product_main.mul (tendsto_inv_atTop_zero.comp tendsto_log_atTop)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [rate_pos] with z hz
  change V z*log z*(log z)⁻¹=_
  field_simp [hz.2.2.ne']

/-- The retained cutoff still has logarithm asymptotic to loglog z. -/
theorem retained_log_ratio : Tendsto (fun z => log (retained z)/log (log z)) atTop (𝓝 1) := by
  have hv := tendsto_log_atTop.comp tendsto_log_atTop
  have hsmall : Tendsto (fun x : ℝ => log x/x) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (1:ℝ) (by norm_num : 0<(1:ℝ))).tendsto_div_nhds_zero
    simpa only [rpow_one] using h
  have h := ((hsmall.comp hv).const_mul 12).const_sub 1
  simp only [mul_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [rate_pos,hv.eventually_gt_atTop 0] with z hz hvz
  change 0 < log (log z) at hvz
  change 1-12*(log (log (log z))/log (log z))=_
  unfold retained
  rw [log_div hz.2.2.ne' (pow_ne_zero 12 hvz.ne'), log_pow]
  field_simp [hvz.ne']
  ring

/-- Not merely V(w₀)→0: V(w₀)·v→e^(-γ) at the manuscript's actual w₀. -/
theorem retained_product_rate : Tendsto (fun z=>V (retained z)*log (log z)) atTop (𝓝 (1/E)) := by
  have h := (product_main.comp retained_tends_infty).div retained_log_ratio one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [retained_tends_infty.eventually_gt_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_gt_atTop 0] with z hz hv
  change 0 < log (log z) at hv
  change V (retained z)*log (retained z)/(log (retained z)/log (log z))=_
  field_simp [(log_pos hz).ne',hv.ne']

/-- The total normalized tree loss need only be o(v/B²), rather than
the manuscript's o(1/B²); the gain is uniform because V(w₀) has no A-dependence. -/
theorem normalized_tree_loss {L : ℝ→ℝ}
    (h : Tendsto (fun z => L z*(rootWindow z)^2/log (log z)) atTop (𝓝 0)) :
    Tendsto (fun z=>V (retained z)*L z/squareRate z) atTop (𝓝 0) := by
  have ht := h.mul retained_product_rate
  rw [zero_mul] at ht
  apply ht.congr'
  filter_upwards [(tendsto_log_atTop.comp tendsto_log_atTop).eventually_gt_atTop 0,
    rate_pos] with z hv hp
  change 0 < log (log z) at hv
  unfold rootWindow squareRate
  field_simp [hv.ne',hp.2.2.ne']

theorem inverse_window_sq (z : ℝ) : 1/(rootWindow z)^2 = squareRate z := by
  simp [rootWindow, squareRate,div_pow]

/-- Even a fixed multiple of the error scale in (1898) is little-o of the
target scale; no rate assumption for the Mertens product at w₀ is supplied. -/
theorem normalized_root_loss (K : ℝ) :
    Tendsto (fun z => (K*V (retained z)/(rootWindow z)^2)/squareRate z) atTop (𝓝 0) := by
  have h := (actual_V_tends_zero.comp retained_tends_infty).const_mul K
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [rate_pos] with z hz
  change K * V (retained z) = _
  rw [show K*V (retained z)/(rootWindow z)^2 =
      K*V (retained z)*squareRate z by rw [←inverse_window_sq];ring]
  rw [mul_div_cancel_right₀ _ hz.1.ne']

/-- Weaker O-scale version of the lower half of (1898) already suffices. -/
theorem lower_of_fixed_loss {Y : ℝ→ℕ} {lam C K : ℝ}
    (hY : Growth Y) (hC : C<lam) (hlam : 0<lam)
    (hcompare : ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
      V z*lowerReference (rootRatio lam Y z)-K*V (retained z)/(rootWindow z)^2
        ≤ (N (Y z) z A:ℝ)/(Y z)) :
    ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
      V z*lowerReference (s (Y z) z)+C*squareRate z ≤ (N (Y z) z A:ℝ)/(Y z) :=
  lower_of_actual_root hY hC hlam (normalized_root_loss K) hcompare

/-- Uniform here means a single scalar envelope, common to all residue classes.
Neither an average over configurations nor pointwise convergence in A suffices. -/
theorem lower_of_tree_loss {Y : ℝ→ℕ} {lam C : ℝ} {L : ℝ→ℝ}
    (hY : Growth Y) (hC : C<lam) (hlam : 0<lam)
    (hscale : Tendsto (fun z=>L z*(rootWindow z)^2/log (log z)) atTop (𝓝 0))
    (hcompare : ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
      V z*lowerReference (rootRatio lam Y z)-V (retained z)*L z ≤ (N (Y z) z A:ℝ)/(Y z)) :
    ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
      V z*lowerReference (s (Y z) z)+C*squareRate z ≤ (N (Y z) z A:ℝ)/(Y z) :=
  lower_of_actual_root hY hC hlam (normalized_tree_loss hscale) hcompare

end
end DotJac20261227.DayLossScale170
