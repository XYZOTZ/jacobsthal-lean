import FixedGain158
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
/-! §158.2 last integration, using genuine a.e. derivative control; no
pointwise differentiability requirement is imposed at the sieve thresholds. -/
open Real Set MeasureTheory Filter
namespace JacobsthalQueue.Fixed
noncomputable section
def dFloor (x : ℝ) := 4/x-(2+3*log 3)/x^2
def primFloor (x : ℝ) := 4*log x+(2+3*log 3)/x

theorem dFloor_integral {b : ℝ} (hb : 2≤b) :
    (∫ x in 2..b, dFloor x) = 4*log (b/2) - (2+3*log 3)*(1/2-1/b) := by
  have pos {x : ℝ} (hx : x∈uIcc 2 b) : 0<x := by
    rw [uIcc_of_le hb] at hx
    linarith [hx.1]
  have hd : ∀ x∈uIcc 2 b, HasDerivAt primFloor (dFloor x) x := by
    intro x hx
    have h0 := (pos hx).ne'
    have h := ((hasDerivAt_log h0).const_mul 4).add
      ((hasDerivAt_const x (2+3*log 3)).fun_div (hasDerivAt_id x) h0)
    convert h using 1 <;> simp only [dFloor,id_eq] <;> try rfl
    field_simp; ring
  have hi : IntervalIntegrable dFloor volume 2 b := by
    apply ContinuousOn.intervalIntegrable; intro x hx
    have h0 := (pos hx).ne'
    unfold dFloor; fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  unfold primFloor
  rw [log_div (by linarith : b≠0) (by norm_num)]
  ring

/-- The sole remaining analytic input here is the manuscript's base value
and a.e. lower bound for A′ obtained from the two Volterra corrections. -/
theorem fixed_gain_from_AE {A : ℝ → ℝ} {b : ℝ} (hb : 2≤b)
    (h2 : (8/3:ℝ) ≤ A 2) (hac : AbsolutelyContinuousOnInterval A 2 b)
    (hder : dFloor ≤ᵐ[volume.restrict (Icc 2 b)] deriv A) :
    8/3+4*log (b/2)-(2+3*log 3)*(1/2-1/b) ≤ A b ∧ 4*log (b/2) < A b := by
  have hi : IntervalIntegrable dFloor volume 2 b := by
    apply ContinuousOn.intervalIntegrable; intro x hx
    rw [uIcc_of_le hb] at hx
    have h0 : 0<x := by linarith [hx.1]
    unfold dFloor; fun_prop (disch := positivity)
  have hm := intervalIntegral.integral_mono_ae_restrict hb hi hac.intervalIntegrable_deriv hder
  rw [dFloor_integral hb,hac.integral_deriv_eq_sub] at hm
  have hmain : 8/3+4*log (b/2)-(2+3*log 3)*(1/2-1/b) ≤ A b := by linarith
  exact ⟨hmain,(gain_strict hb).trans_le hmain⟩
end
end JacobsthalQueue.Fixed
