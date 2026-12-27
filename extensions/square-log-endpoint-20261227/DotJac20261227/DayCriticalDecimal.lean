import JacobsthalResearch.FineEuler

open Real Filter JacobsthalResearch JacobsthalResearch.Precision
namespace DotJac20261227.DayCriticalDecimal
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 6000

/-- Tighten log 2 via two rational order-30 Taylor certificates. -/
theorem log_two_precise :
    0.6931471805599453094172321 < log 2 ∧ log 2 < 0.6931471805599453094172322 := by
  rw [lt_log_iff_exp_lt (by norm_num),log_lt_iff_lt_exp (by norm_num)]
  constructor
  · refine lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (n := 30) (by norm_num)) ?_
    simp_rw [Finset.sum_range_succ,Nat.factorial_succ]
    norm_num
  · refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 30)
    simp_rw [Finset.sum_range_succ,Nat.factorial_succ]
    norm_num

/-- Squeeze Euler's constant with the genuine harmonic number at 256.
The width is controlled by 1/(240 256^8), not printed float values. -/
theorem gamma_precise :
    0.577215664901532860606510 < eulerMascheroniConstant ∧
      eulerMascheroniConstant < 0.577215664901532860606740 := by
  obtain ⟨hl,hu⟩ := euler_interval (n := 256) (by norm_num)
  have h256 : log 256 = 8*log 2 := by
    have h := log_pow (2:ℝ) 8
    norm_num at h
    exact h
  obtain ⟨hlogl,hlogu⟩ := log_two_precise
  constructor
  · refine lt_of_lt_of_le ?_ hl
    norm_num [corrected,c₈,c₆,correction]
    linarith
  · refine lt_of_le_of_lt hu ?_
    norm_num [corrected,c₆,correction]
    linarith

theorem exp_gamma_precise :
    1.78107241799019798523649 < exp eulerMascheroniConstant ∧
      exp eulerMascheroniConstant < 1.78107241799019798523692 := by
  constructor
  · refine lt_trans ?_ (exp_lt_exp.mpr gamma_precise.1)
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 30)
    simp_rw [Finset.sum_range_succ,Nat.factorial_succ]
    norm_num
  · refine lt_trans (exp_lt_exp.mpr gamma_precise.2) ?_
    refine lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (n := 30) (by norm_num)) ?_
    simp_rw [Finset.sum_range_succ,Nat.factorial_succ]
    norm_num

/-- Both endpoints are exact rationals. The original displayed decimal
is below, not above, the exact critical coefficient. -/
theorem critical_decimal_interval :
    let e := exp eulerMascheroniConstant
    1.4994651597155250443 < (4*e^2+1)/(2*(4*e^2-4*e-1)) ∧
      (4*e^2+1)/(2*(4*e^2-4*e-1)) < 1.4994651597155250444 := by
  let e := exp eulerMascheroniConstant
  change _ < (4*e^2+1)/(2*(4*e^2-4*e-1)) ∧ (4*e^2+1)/(2*(4*e^2-4*e-1)) < _
  have hl : 1.78107241799019798523649 < e := exp_gamma_precise.1
  have hu : e < 1.78107241799019798523692 := exp_gamma_precise.2
  have hs₁ : (1.78107241799019798523649:ℝ)^2 ≤ e^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl.le)
      (show 0 ≤ e+1.78107241799019798523649 by linarith only [hl])]
  have hs₂ : e^2 ≤ (1.78107241799019798523692:ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu.le)
      (show 0 ≤ 1.78107241799019798523692+e by linarith only [hl])]
  have hd : 0 < 2*(4*e^2-4*e-1) := by linarith only [hs₁,hu]
  constructor
  · apply (lt_div_iff₀ hd).mpr
    linarith only [hs₂,hl]
  · apply (div_lt_iff₀ hd).mpr
    linarith only [hs₁,hu]

end
end DotJac20261227.DayCriticalDecimal