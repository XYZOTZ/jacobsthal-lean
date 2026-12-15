import JacobsthalResearch.EulerLower

open Real

namespace JacobsthalResearch
noncomputable section

/-- 式 (1625) 的闭式。与积分定义的相等性是单独的数学问题。 -/
def meanCost : ℝ := 4 * exp eulerMascheroniConstant * (exp eulerMascheroniConstant - 1) - 1

def boundaryI (u : ℝ) : ℝ :=
  2 - u / 4 - 3 * u / 2 * log u + u / 2 * (log u) ^ 2 + 11 / (12 * u)

def coefficient (u : ℝ) : ℝ := u + u * boundaryI u / meanCost

theorem meanCost_lower : 4.5645818 < meanCost := by
  unfold meanCost
  nlinarith only [exp_gamma_lower, sq_nonneg (exp eulerMascheroniConstant - 1.781072)]

theorem meanCost_pos : 0 < meanCost := by linarith [meanCost_lower]

theorem log_lambda_upper : log (2219 / 1000) < 0.79705665 := by
  apply (log_lt_iff_lt_exp (by norm_num)).mpr
  refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 12)
  simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
  norm_num

theorem boundaryI_lower : -0.08978949 < boundaryI (2219 / 1000) := by
  unfold boundaryI
  nlinarith only [log_lambda_upper, sq_nonneg (log (2219 / 1000) - 0.79705665)]

theorem fixed_margin :
    43507 / 20000 < coefficient (2219 / 1000) - 1 / 10000000 := by
  unfold coefficient
  rw [lt_sub_iff_add_lt, ← sub_lt_iff_lt_add', lt_div_iff₀ meanCost_pos]
  linarith only [meanCost_lower, boundaryI_lower]

theorem fixed_parameters :
    (2 : ℝ) ≤ 2219 / 1000 ∧ (2219 : ℝ) / 1000 < 3 ∧
    (0 : ℝ) < 1 / 10000000 ∧ (1 : ℝ) / 10000000 ≤ 1 / 100 ∧
    (12 : ℝ) < (1 / 10000000) * (240000001 : ℕ) / 2 ∧
    43507 / 20000 < coefficient (2219 / 1000) - 1 / 10000000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fixed_margin⟩ <;> norm_num

end
end JacobsthalResearch
