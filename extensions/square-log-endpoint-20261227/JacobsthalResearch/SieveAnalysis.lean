import JacobsthalResearch.SieveModel
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Filter Real Set OAI.Erdos970 NumberTheoryLean FinitePathGeometry
open BuchstabBridge LinearSieveFunctions ReferenceDifferentiation DerivativeWeights
open scoped Topology

namespace JacobsthalResearch.Sieve
noncomputable section

theorem V_log : Tendsto (fun z => V z * log z) atTop (𝓝 (exp eulerMascheroniConstant)⁻¹) := by
  have ht := (ReferenceMertens.normalization_tendsto_one.inv₀ (by norm_num : (1:ℝ) ≠ 0)).const_mul
    (exp (-eulerMascheroniConstant))
  rw [inv_one, mul_one, exp_neg] at ht
  apply ht.congr
  intro z
  rw [V, ErdosInverseEuler.smallEuler_eq_primeProduct, ReferenceMertens.normalization, exp_neg, inv_div]
  field_simp

theorem log_w : Tendsto (fun z => log (w z) / log (log z)) atTop (𝓝 1) := by
  have ht : Tendsto (fun z => log (log (log z)) / log (log z)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_log_atTop.comp tendsto_log_atTop)
  have ht' := (ht.const_mul 2).const_sub 1
  rw [mul_zero,sub_zero] at ht'
  apply ht'.congr'
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 1] with z hz
  have hl := log_pos hz
  rw [w, log_div (by linarith) (by positivity), log_pow]
  push_cast
  field_simp

theorem w_tendsto : Tendsto w atTop atTop := by
  have ht : Tendsto (fun z => log (w z)) atTop atTop := by
    have h := (tendsto_log_atTop.comp tendsto_log_atTop).atTop_mul_pos
      (by norm_num : (0:ℝ) < 1) log_w
    apply h.congr'
    filter_upwards [tendsto_log_atTop.eventually_gt_atTop 1] with z hz
    exact mul_div_cancel₀ _ (log_pos hz).ne'
  apply (tendsto_exp_atTop.comp ht).congr'
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 1] with z hz
  have hw : 0 < w z := div_pos (by linarith) (sq_pos_of_pos (log_pos hz))
  exact exp_log hw

theorem B_tendsto : Tendsto B atTop atTop := by
  have hs := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (s:=1/2) (by norm_num)).bound
    (by norm_num : (0:ℝ)<1)
  refine tendsto_atTop_mono' atTop ?_ (tendsto_sqrt_atTop.comp tendsto_log_atTop)
  filter_upwards [tendsto_log_atTop.eventually hs, w_tendsto.eventually_gt_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_gt_atTop 1] with z h hw hl hz
  have hz' : 0 < log z := by linarith
  change 1 ≤ log (log z) at hl
  have hb : (log (log z))^2 ≤ √(log z) := by
    simpa only [rpow_ofNat, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (log (log z))), one_mul,
      ← sqrt_eq_rpow, abs_of_nonneg (sqrt_nonneg _)] using h
  have hw' : w z ≤ log z := div_le_self hz'.le (by nlinarith)
  have hc : log (w z) ≤ √(log z) := (log_le_log (by linarith) hw').trans (by nlinarith)
  apply (le_div_iff₀ (log_pos hw)).mpr
  exact (mul_le_mul_of_nonneg_left hc (sqrt_nonneg _)).trans_eq (mul_self_sqrt hz'.le)

theorem rate_pos : ∀ᶠ z : ℝ in atTop, 0 < rate z := by
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 1] with z hz
  exact div_pos (log_pos hz) (sq_pos_of_pos (by linarith))

def modelD (i : Side) (x : ℝ) := σ i * weight i x / x^2

theorem modelD_two (i : Side) : modelD i 2 = σ i * exp eulerMascheroniConstant * d i := by
  cases i
  · rw [modelD, weight, phiEven_initial le_rfl]
    norm_num [evenInitial, sieveA, σ, d]
    ring
  · rw [modelD, weight, phiOdd_initial (by norm_num)]
    norm_num [sieveA, σ, d]
    ring

theorem modelD_cont (i : Side) : ContinuousAt (modelD i) 2 := by
  have hw : ContinuousAt (weight i) 2 := by
    cases i with
    | even => exact phiEven_continuousAt (by norm_num)
    | odd =>
      apply (continuousAt_const (y := sieveA)).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds (by norm_num : (2:ℝ)<3)] with t ht
      exact phiOdd_initial (le_of_lt ht)
  exact (continuousAt_const.mul hw).div (continuousAt_id.pow 2) (by norm_num)

theorem model_deriv (i : Side) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (model i) (modelD i x) x := by
  cases i with
  | even =>
    rw [modelD, σ, one_mul, weight]
    by_cases hl : x ≤ 2
    · rw [phiEven_initial hl]
      apply (startingExtension_hasDerivAt hx).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds (show x < 4 by linarith)] with t ht
      exact parent_even_eq_starting (le_of_lt ht)
    · apply (f_hasDerivAt (lt_of_not_ge hl)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds (lt_of_not_ge hl)] with t ht
      exact parent_even_eq_ordinary (le_of_lt ht)
  | odd =>
    rw [modelD, σ, neg_one_mul, weight]
    exact F_hasDerivAt (by linarith)

theorem moving_slope (i : Side) {x y : ℝ → ℝ}
    (hx : Tendsto x atTop (𝓝 2)) (hy : Tendsto y atTop (𝓝 2))
    (hxy : ∀ᶠ z in atTop, x z < y z) :
    Tendsto (fun z => (model i (y z) - model i (x z)) / (y z - x z)) atTop
      (𝓝 (σ i * exp eulerMascheroniConstant * d i)) := by
  rw [← modelD_two i]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
    ((modelD_cont i).tendsto.eventually (Metric.ball_mem_nhds _ hε))
  filter_upwards [(tendsto_order.mp hx).1 1 (by norm_num), hxy,
    (tendsto_order.mp hx).1 (2-δ) (by linarith), (tendsto_order.mp hy).2 (2+δ) (by linarith)]
    with z hz hlt h1 h2
  obtain ⟨c,⟨hl,hu⟩,hc⟩ := exists_hasDerivAt_eq_slope (model i) (modelD i) hlt
    (fun t ht => (model_deriv i (hz.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => model_deriv i (hz.trans ht.1))
  rw [← hc]
  exact h (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)

theorem d_pos (i : Side) : 0 < d i := by cases i <;> norm_num [d]

theorem σ_sq (i : Side) : σ i * σ i = 1 := by cases i <;> norm_num [σ]

theorem ratio_identity (u a : ℝ) (Y : ℕ) {z : ℝ} (hz : 1 < z) (hw : 1 < w z) :
    r u a Y z / B z = s Y z + (u-a) / B z := by
  have h := log_pos hz
  have h' := log_pos hw
  unfold r s B
  field_simp
  ring

theorem ratio_limit {Y : ℝ → ℕ} (h : Growth Y) (u a : ℝ) :
    Tendsto (fun z => r u a (Y z) z / B z) atTop (𝓝 2) := by
  have hc : Tendsto (fun _ : ℝ => u-a) atTop (𝓝 (u-a)) := tendsto_const_nhds
  have ht := Tendsto.add h (hc.div_atTop B_tendsto)
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),w_tendsto.eventually_gt_atTop 1] with z hz hw
  exact (ratio_identity _ _ _ hz hw).symm

theorem model_shift {Y : ℝ → ℕ} (h : Growth Y) (i : Side) {u a : ℝ} (ha : a < u) :
    Tendsto (fun z => σ i * B z * (model i (r u a (Y z) z / B z) - model i (s (Y z) z))) atTop
      (𝓝 (exp eulerMascheroniConstant * d i * (u-a))) := by
  have hh : ∀ᶠ z in atTop, s (Y z) z < r u a (Y z) z / B z := by
    filter_upwards [eventually_gt_atTop (1:ℝ),w_tendsto.eventually_gt_atTop 1,
      B_tendsto.eventually_gt_atTop 0] with z hz hw hb
    rw [ratio_identity _ _ _ hz hw]
    exact lt_add_of_pos_right _ (div_pos (sub_pos.mpr ha) hb)
  have ht := (moving_slope i h (ratio_limit h u a) hh).const_mul (σ i * (u-a))
  rw [show σ i * (u-a) * (σ i * exp eulerMascheroniConstant * d i) =
      exp eulerMascheroniConstant * d i * (u-a) by
        linear_combination (exp eulerMascheroniConstant * d i * (u-a)) * σ_sq i] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),w_tendsto.eventually_gt_atTop 1,
    B_tendsto.eventually_gt_atTop 0] with z hz hw hb
  rw [ratio_identity _ _ _ hz hw, add_sub_cancel_left]
  have hp := sub_pos.mpr ha
  field_simp

theorem small_product_limit :
    Tendsto (fun z => V (w z) / (B z ^ 2 * rate z)) atTop
      (𝓝 (exp eulerMascheroniConstant)⁻¹) := by
  have ht := (V_log.comp w_tendsto).mul log_w
  rw [mul_one] at ht
  apply ht.congr'
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 1, w_tendsto.eventually_gt_atTop 1]
    with z hz hw
  have hp := log_pos hz
  have hq := log_pos hw
  have hr : 0 < log z := by linarith
  simp only [Function.comp_apply, B, rate]
  field_simp

theorem large_product_limit :
    Tendsto (fun z => V z / (B z * rate z)) atTop
      (𝓝 (exp eulerMascheroniConstant)⁻¹) := by
  have ht := V_log.mul log_w
  rw [mul_one] at ht
  apply ht.congr'
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 1, w_tendsto.eventually_gt_atTop 1]
    with z hz hw
  have hp := log_pos hz
  have hq := log_pos hw
  have hr : 0 < log z := by linarith
  unfold B rate
  field_simp

end
end JacobsthalResearch.Sieve
