import JacobsthalResearch.Coefficient

open Real Set MeasureTheory

namespace JacobsthalResearch
noncomputable section

/-- 到达下界节点后，新旧规则之间的差异只取决于最后一个指数和剩余量。 -/
def extraExclusion (u x r : ℝ) : Prop := 2 * x ≤ r ∧ r < x + u

theorem no_two_further_steps {u x r t y : ℝ} (hu : u < 3)
    (hx : extraExclusion u x r) (ht : 1 ≤ t) (hy : 1 ≤ y) :
    r - t - y < max (2 * y) (y + u) := by
  exact lt_of_lt_of_le (by linarith [hx.1, hx.2] : r - t - y < y + u) (le_max_right _ _)

def lossDensity (u x : ℝ) : ℝ :=
  (1 - log x) * ((x + u) ^ 3 - (2 * x) ^ 3) / (3 * x ^ 2)

def boundaryLoss (u : ℝ) : ℝ := ∫ x in (1 : ℝ)..u, lossDensity u x

private def primitive (u x : ℝ) : ℝ :=
  (-7/3) * (3 * x ^ 2 / 4 - x ^ 2 * log x / 2) +
  u * (2 * x - x * log x) +
  u ^ 2 * (log x - log x ^ 2 / 2) + (u ^ 3 / 3) * (log x / x)

set_option maxHeartbeats 800000 in
private theorem primitive_deriv (u : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (primitive u) (lossDensity u x) x := by
  have hi := hasDerivAt_id' x
  have hl := hi.log hx.ne'
  have hs := hi.pow 2
  have h₁ := (((hs.const_mul 3).div_const 4).sub ((hs.mul hl).div_const 2)).const_mul (-7/3)
  have h₂ := ((hi.const_mul 2).sub (hi.mul hl)).const_mul u
  have h₃ := (hl.sub ((hl.pow 2).div_const 2)).const_mul (u ^ 2)
  have h₄ := (hl.div hi hx.ne').const_mul (u ^ 3 / 3)
  convert (((h₁.add h₂).add h₃).add h₄) using 1
  · rfl
  dsimp [lossDensity]
  field_simp
  ring

theorem lossDensity_integrable {u : ℝ} (hu : 1 ≤ u) :
    IntervalIntegrable (lossDensity u) volume 1 u := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hu]
  intro x hx
  have hx0 := zero_lt_one.trans_le hx.1
  unfold lossDensity
  exact (ContinuousAt.div (by fun_prop (disch := positivity)) (by fun_prop)
    (by positivity)).continuousWithinAt

/-- 对单步局部修正直接积分，得到与 (1625) 同一闭式。 -/
theorem boundaryLoss_eq {u : ℝ} (hu : 1 ≤ u) :
    8 / 3 - boundaryLoss u = u * boundaryI u := by
  have hp : 0 < u := zero_lt_one.trans_le hu
  have hd : ∀ x ∈ uIcc 1 u, HasDerivAt (primitive u) (lossDensity u x) x := by
    rw [uIcc_of_le hu]
    exact fun x hx => primitive_deriv u (zero_lt_one.trans_le hx.1)
  rw [boundaryLoss, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (lossDensity_integrable hu)]
  unfold primitive boundaryI
  rw [log_one]
  field_simp
  ring

theorem coefficient_from_loss {u : ℝ} (hu : 1 ≤ u) :
    u + (8 / 3 - boundaryLoss u) / meanCost = coefficient u := by
  rw [boundaryLoss_eq hu, coefficient]

end
end JacobsthalResearch
