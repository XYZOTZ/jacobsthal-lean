import JacobsthalResearch.SieveAnalysis
import JacobsthalGeneral.Research.ReferenceExpansion

open Real Filter OAI.Erdos970 NumberTheoryLean FinitePathGeometry PrimeHistories PrimeBinMembership
open ReferenceSourcePrimeSets ReferenceMertens ReferenceProductsBasics
open scoped Topology

namespace JacobsthalResearch.Sieve
noncomputable section
open Occupation

def root (g : Gate) (i : Side) (a : ℝ) (Y : ℕ) (z : ℝ) : Node :=
  ⟨i, r g.u a Y z / B z, 2 * r g.u a Y z, 2 * B z, true⟩

theorem W_power {z : ℝ} (hz : 1 < z) (hw : 1 < w z) : w z ^ B z = z := by
  rw [B, rpow_def_of_pos (by linarith : 0 < w z), mul_div_cancel₀ _ (log_pos hw).ne',
    exp_log (by linarith)]

theorem W_lt : ∀ᶠ z : ℝ in atTop, w z < z := by
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 1, eventually_gt_atTop (1:ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1] with z hl hz hh
  change 1 ≤ log (log z) at hh
  exact (div_le_self (show 0 ≤ log z by linarith)
    (show 1 ≤ (log (log z))^2 by nlinarith)).trans_lt (by linarith [log_le_sub_one_of_pos (by linarith : 0 < z)])

theorem general_family (g : Gate) (i : Side) (a : ℝ) {Y : ℝ → ℕ} (h : Growth Y) :
    Family atTop (fun z => √(w z)) (fun z => root g i a (Y z) z) 6 := by
  refine ⟨by norm_num, tendsto_sqrt_atTop.comp w_tendsto,
    B_tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2), ?_⟩
  have ht := ratio_limit h g.u a
  filter_upwards [(tendsto_order.mp ht).1 (199/100) (by norm_num),
    (tendsto_order.mp ht).2 (23/10) (by norm_num), B_tendsto.eventually_gt_atTop 0,
    (tendsto_order.mp log_w).1 (1/2) (by norm_num), w_tendsto.eventually_ge_atTop 2,
    (tendsto_log_atTop.comp w_tendsto).eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_gt_atTop 1] with z hlo hhi hb hlog hw hw' hz
  change 1 ≤ log (w z) at hw'
  have hr : 0 < r g.u a (Y z) z / B z := by linarith
  refine ⟨?_, ?_, hlo.le, hhi.le, ?_⟩
  · change log (2 * B z) ≤ 6 * log (√(w z))
    have h1 := (lt_div_iff₀ (log_pos hz)).mp hlog
    have h2 : B z ≤ log z := div_le_self (by linarith) hw'
    rw [log_mul (by norm_num) hb.ne', log_sqrt (by linarith)]
    linarith [log_le_log hb h2, log_le_log (by norm_num : (0:ℝ)<2) hw]
  · change Valid i (r g.u a (Y z) z / B z)
    cases i <;> rw [Valid] <;> linarith
  · change 2 * B z = (2 * r g.u a (Y z) z) / (r g.u a (Y z) z / B z)
    rw [eq_div_iff hr.ne']
    field_simp

def rawTerm (g : Gate) (i : Side) (a : ℝ) (Y : ℕ) (z : ℝ) : ℝ :=
  σ i * (B z)^2 * (P g i a Y z - V z / V (w z) * model i (r g.u a Y z / B z))

theorem raw_eq [g : Gate] (i : Side) (a : ℝ) (Y : ℕ) {z : ℝ}
    (hz : 1 < z) (hw : 1 < w z) (hwt : w z < z) :
    ErdosContinuousAnomaly.sideSign i * referenceError (√(w z)) (root g i a Y z) =
      rawTerm g i a Y z := by
  have he : ErdosContinuousAnomaly.sideSign i = σ i := by cases i <;> rfl
  rw [he, referenceError, sq_sqrt (by linarith)]
  simp only [root, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hp := (zero_lt_one.trans hw).le
  rw [sourcePrimes, referenceProduct, W_power hz hw, availablePrimes_closed, primesBetween_eq_sdiff hp,
    closed_product_ratio hp hwt.le, rawTerm, V, V, ErdosInverseEuler.smallEuler_eq_primeProduct,
    ErdosInverseEuler.smallEuler_eq_primeProduct, mul_assoc]
  rfl

theorem raw_limit (g : Gate) (i : Side) (a : ℝ) {Y : ℝ → ℕ} (h : Growth Y) :
    Tendsto (fun z => rawTerm g i a (Y z) z) atTop
      (𝓝 (exp eulerMascheroniConstant * d i * (g.u * boundaryI g.u / meanCost))) := by
  letI : ArithmeticGate := ⟨2,le_rfl,by norm_num⟩
  letI : Window := Window.of (Y:=Y) h i 1 (by norm_num) le_rfl
  letI : Gate := g
  have ht := (general_family g i a h).reference_limit (ratio_limit h g.u a) i (fun _ => rfl)
  have he : multiplier i = d i := by cases i <;> rfl
  rw [he] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ), w_tendsto.eventually_gt_atTop 1, W_lt]
    with z hz hw hwt
  exact raw_eq i a _ hz hw hwt

end
end JacobsthalResearch.Sieve
