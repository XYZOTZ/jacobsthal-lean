import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover the sign and first-order coefficient of the lower sieve profile
at s=2 from below. This unsigned/signed distinction matters in (1882). -/
open Real
namespace JacobsthalQueue
noncomputable section

/-- The two elementary tangent bounds, valid on the entire open interval (0,1). -/
theorem log_one_sub_bounds {t : ℝ} (ht : 0 ≤ t) (h1 : t < 1) :
    -t/(1-t) ≤ log (1-t) ∧ log (1-t) ≤ -t := by
  have hp := sub_pos.mpr h1
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  constructor
  · have he : (1-t)⁻¹ - 1 = t/(1-t) := by field_simp; ring
    rw [he] at hl
    rw [neg_div]
    linarith
  · linarith [log_le_sub_one_of_pos hp]

def lowerProfile (E s : ℝ) : ℝ := 2*E*log (s-1)/s
def normalizedLoss (t : ℝ) : ℝ := -2*log (1-t)/(t*(2-t))

theorem exact_benchmark {E t : ℝ} (ht : 0 < t) (h1 : t < 1) :
    lowerProfile E (2-t) = -E*t*normalizedLoss t := by
  unfold lowerProfile normalizedLoss
  rw [show 2-t-1 = 1-t by ring]
  field_simp

theorem normalizedLoss_bounds {t : ℝ} (ht : 0 < t) (h1 : t < 1) :
    2/(2-t) ≤ normalizedLoss t ∧
    normalizedLoss t ≤ 2/((1-t)*(2-t)) := by
  obtain ⟨hl,hu⟩ := log_one_sub_bounds ht.le h1
  have h0 := sub_pos.mpr h1
  have h2 : 0 < 2-t := by linarith
  have hp := mul_pos ht h2
  unfold normalizedLoss
  constructor
  · apply (le_div_iff₀ hp).mpr
    have he : 2/(2-t)*(t*(2-t)) = 2*t := by field_simp
    rw [he]
    linarith
  · apply (div_le_iff₀ hp).mpr
    have he : 2/((1-t)*(2-t))*(t*(2-t)) = 2*t/(1-t) := by field_simp
    rw [he, mul_div_assoc]
    rw [neg_div] at hl
    linarith

/-- An explicit first-order modulus instead of appealing to a derivative:
the normalized loss is between 1 and 1+4t throughout 0<t≤1/2. -/
theorem loss_near_two {t : ℝ} (ht : 0 < t) (hhalf : t ≤ 1/2) :
    1 ≤ normalizedLoss t ∧ normalizedLoss t ≤ 1+4*t := by
  obtain ⟨hl,hu⟩ := normalizedLoss_bounds ht (by linarith)
  have h2 : 0 < 2-t := by linarith
  have hden : 0 < (1-t)*(2-t) := mul_pos (by linarith) h2
  constructor
  · exact le_trans ((le_div_iff₀ h2).mpr (by linarith)) hl
  · refine hu.trans ((div_le_iff₀ hden).mpr ?_)
    have hh : 0 ≤ t^2*(4*t) := by positivity
    have hh' := mul_nonneg ht.le (show 0 ≤ 1/2-t by linarith)
    nlinarith [mul_nonneg hh' (show 0 ≤ 9-4*t by linarith)]

end
end JacobsthalQueue