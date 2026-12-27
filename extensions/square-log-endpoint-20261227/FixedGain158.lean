import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! §158, formulas (1755), (1758), and §163.5. The integral inserted into
A′'s lower bound is evaluated without any assumption about sieve behavior. -/
open Real Set MeasureTheory
namespace JacobsthalQueue.Fixed
noncomputable section
def gainDensity (b r : ℝ) := (2*r-1)/b^2*(3/r-1/b)
def gainPrim (b r : ℝ) := ((6+1/b)*r - 3*log r - r^2/b)/b^2

theorem gain_deriv {b r : ℝ} (hb : 0<b) (hr : 0<r) :
    HasDerivAt (gainPrim b) (gainDensity b r) r := by
  have h := ((((hasDerivAt_id r).const_mul (6+1/b)).sub ((hasDerivAt_log hr.ne').const_mul 3)).sub
    (((hasDerivAt_id r).pow 2).div_const b)).div_const (b^2)
  convert h using 1
  · unfold gainPrim; rfl
  · unfold gainDensity
    simp only [id_eq]
    field_simp
    ring

theorem gain_integral {b : ℝ} (hb : 2≤b) :
    (∫ r in (b+1)..(3*b), gainDensity b r) =
      (4*b-2-3*log (3*b/(b+1)))/b^2 := by
  have hb₀ : 0 < b := by linarith
  have he : b+1 ≤ 3*b := by linarith
  have hp {x : ℝ} (hx : x ∈ uIcc (b+1) (3*b)) : 0<x := by
    rw [uIcc_of_le he] at hx
    linarith [hx.1]
  have hd : ∀ x ∈ uIcc (b+1) (3*b), HasDerivAt (gainPrim b) (gainDensity b x) x :=
    fun _ hx => gain_deriv hb₀ (hp hx)
  have hi : IntervalIntegrable (gainDensity b) volume (b+1) (3*b) := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    have hx₀ := hp hx
    unfold gainDensity
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  unfold gainPrim
  rw [log_div (by positivity) (by positivity)]
  field_simp
  ring

theorem gain_integral_lower {b : ℝ} (hb : 2≤b) :
    4/b-(2+3*log 3)/b^2 ≤ ∫ r in (b+1)..(3*b),gainDensity b r := by
  rw [gain_integral hb]
  have hb₀ : 0<b := by linarith
  have hfrac : 3*b/(b+1) ≤ (3:ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hlog := log_le_log (by positivity : 0<3*b/(b+1)) hfrac
  apply (le_div_iff₀ (sq_pos_of_pos hb₀)).mpr
  have he : (4/b-(2+3*log 3)/b^2)*b^2 = 4*b-(2+3*log 3) := by field_simp
  rw [he]
  linarith

theorem log_three_lt : log 3 < (10/9:ℝ) := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 6)
  simp_rw [Finset.sum_range_succ,Nat.factorial_succ]
  norm_num

theorem gain_strict {b : ℝ} (hb : 2≤b) :
    4*log (b/2) < 8/3+4*log (b/2)-(2+3*log 3)*(1/2-1/b) := by
  have hb₀ : 0<b := by linarith
  have hl : 0 < log (3:ℝ) := log_pos (by norm_num)
  have hh := mul_nonneg (show 0 ≤ 2+3*log 3 by linarith) (inv_nonneg.mpr hb₀.le)
  simp only [one_div] at *
  nlinarith [log_three_lt]

/-- Fixed, explicit choice of the sieve parameter from the §158.2 lower
bound. There is no dependence on the later variable z. -/
theorem exists_fixed_gain {A : ℝ→ℝ} (h : ∀ D : ℝ, 2≤D → 4*log (D/2)<A D)
    (K : ℝ) : ∃ D : ℝ, 2≤D ∧ K < A D := by
  let t := max 0 K
  let D := (2:ℝ)*exp t
  have ht : 0≤t := le_max_left .. 
  have hD : 2 ≤ D := by dsimp [D]; linarith [one_le_exp ht]
  have he : D/2 = exp t := by dsimp [D]; ring
  have hh := h D hD
  rw [he,log_exp] at hh
  exact ⟨D,hD,by linarith [show K≤t from le_max_right ..]⟩

end
end JacobsthalQueue.Fixed