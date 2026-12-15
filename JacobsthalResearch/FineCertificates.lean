import JacobsthalResearch.FineEuler

open Real Filter

namespace JacobsthalResearch.Precision
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

theorem log_two :
    0.69314718055994530 < log 2 ∧ log 2 < 0.69314718055994532 := by
  rw [lt_log_iff_exp_lt (by norm_num),log_lt_iff_lt_exp (by norm_num)]
  constructor
  · refine lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (n := 20) (by norm_num)) ?_
    simp_rw [Finset.sum_range_succ,Nat.factorial_succ]
    norm_num
  · refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 20)
    simp_rw [Finset.sum_range_succ,Nat.factorial_succ]
    norm_num

theorem log_chosen :
    0.79705664395045686 < log (2219/1000) ∧ log (2219/1000) < 0.79705664395045688 := by
  rw [lt_log_iff_exp_lt (by norm_num),log_lt_iff_lt_exp (by norm_num)]
  constructor
  · refine lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (n := 20) (by norm_num)) ?_
    simp_rw [Finset.sum_range_succ,Nat.factorial_succ]
    norm_num
  · refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 20)
    simp_rw [Finset.sum_range_succ,Nat.factorial_succ]
    norm_num

theorem log_near_peak :
    0.79691974408888616 < log 2.21869624 ∧ log 2.21869624 < 0.79691974408888617 := by
  rw [lt_log_iff_exp_lt (by norm_num),log_lt_iff_lt_exp (by norm_num)]
  constructor
  · refine lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (n := 20) (by norm_num)) ?_
    simp_rw [Finset.sum_range_succ,Nat.factorial_succ]
    norm_num
  · refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 20)
    simp_rw [Finset.sum_range_succ,Nat.factorial_succ]
    norm_num

theorem gamma :
    0.57721566490153275 < eulerMascheroniConstant ∧
      eulerMascheroniConstant < 0.5772156649015368 := by
  obtain ⟨hl,hu⟩ := euler_interval (n := 32) (by norm_num)
  have h32 : log 32 = 5*log 2 := by
    have h := log_pow (2:ℝ) 5
    norm_num at h
    exact h
  have ht := log_two
  constructor
  · refine lt_of_lt_of_le ?_ hl
    norm_num [corrected,c₈,c₆,correction]
    linarith
  · refine lt_of_le_of_lt hu ?_
    norm_num [corrected,c₆,correction]
    linarith

theorem exp_gamma :
    1.781072417990197 < exp eulerMascheroniConstant ∧
      exp eulerMascheroniConstant < 1.781072417990206 := by
  constructor
  · refine lt_trans ?_ (exp_lt_exp.mpr gamma.1)
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 20)
    simp_rw [Finset.sum_range_succ,Nat.factorial_succ]
    norm_num
  · refine lt_trans (exp_lt_exp.mpr gamma.2) ?_
    refine lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (n := 20) (by norm_num)) ?_
    simp_rw [Finset.sum_range_succ,Nat.factorial_succ]
    norm_num

theorem cost :
    4.56458616054098 < meanCost ∧ meanCost < 4.56458616054111 := by
  obtain ⟨hl,hu⟩ := exp_gamma
  unfold meanCost
  constructor
  · nlinarith only [hl,sq_nonneg (exp eulerMascheroniConstant - 1.781072417990197)]
  · nlinarith only [mul_pos (sub_pos.mpr hu)
      (show 0 < exp eulerMascheroniConstant + 1.781072417990206 - 1 by linarith)]

theorem integral_chosen :
    -0.0897894795265171 < boundaryI (2219/1000) ∧
      boundaryI (2219/1000) < -0.0897894795265168 := by
  obtain ⟨hl,hu⟩ := log_chosen
  unfold boundaryI
  constructor
  · nlinarith only [hu,sq_nonneg (log (2219/1000) - 0.79705664395045688)]
  · nlinarith only [hl,mul_pos (sub_pos.mpr hl) (sub_pos.mpr hu)]

theorem integral_two :
    0.3593448055716987 < boundaryI 2 ∧ boundaryI 2 < 0.359344805571699 := by
  obtain ⟨hl,hu⟩ := log_two
  unfold boundaryI
  constructor
  · nlinarith only [hu,sq_nonneg (log 2 - 0.69314718055994532)]
  · nlinarith only [hl,mul_pos (sub_pos.mpr hl) (sub_pos.mpr hu)]

theorem integral_near_peak :
    -0.0891767685784699 < boundaryI 2.21869624 ∧
      boundaryI 2.21869624 < -0.0891767685784696 := by
  obtain ⟨hl,hu⟩ := log_near_peak
  unfold boundaryI
  constructor
  · nlinarith only [hu,sq_nonneg (log 2.21869624 - 0.79691974408888617)]
  · nlinarith only [hl,mul_pos (sub_pos.mpr hl) (sub_pos.mpr hu)]

/-- 与第 147.4 节的数值表逐项核对。 -/
theorem section147_table :
    (4.56458616038 < meanCost ∧ meanCost < 4.56458616131) ∧
    (-0.08978947953 < boundaryI (2219/1000) ∧ boundaryI (2219/1000) < -0.08978947952) ∧
    (2.15744901854 < coefficient 2 ∧ coefficient 2 < 2.15744901858) ∧
    (2.17535029155 < coefficient (2219/1000) ∧ coefficient (2219/1000) < 2.17535029157) := by
  have hm := cost
  have h₁ := integral_two
  have h₂ := integral_chosen
  refine ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [coefficient,← sub_lt_iff_lt_add',lt_div_iff₀ meanCost_pos]; linarith
  · rw [coefficient,← lt_sub_iff_add_lt',div_lt_iff₀ meanCost_pos]; linarith
  · rw [coefficient,← sub_lt_iff_lt_add',lt_div_iff₀ meanCost_pos]; linarith
  · rw [coefficient,← lt_sub_iff_add_lt',div_lt_iff₀ meanCost_pos]; linarith

theorem K_near_peak :
    2.17535032556622 < coefficient 2.21869624 ∧
      coefficient 2.21869624 < 2.175350325566229 := by
  have hm := cost
  have h := integral_near_peak
  constructor
  · rw [coefficient,← sub_lt_iff_lt_add',lt_div_iff₀ meanCost_pos]; linarith
  · rw [coefficient,← lt_sub_iff_add_lt',div_lt_iff₀ meanCost_pos]; linarith

end
end JacobsthalResearch.Precision
