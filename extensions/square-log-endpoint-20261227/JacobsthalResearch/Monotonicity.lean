import JacobsthalResearch.EulerUpper

open Real Set

namespace JacobsthalResearch
noncomputable section

theorem coefficient_two : 2.15744 < coefficient 2 := by
  have hI : 0.35934 < boundaryI 2 := by
    unfold boundaryI
    nlinarith only [log_two_lt_d9, sq_nonneg (log 2 - 0.693147181)]
  rw [coefficient, ← sub_lt_iff_lt_add', lt_div_iff₀ meanCost_pos]
  linarith only [hI, EulerUpper.meanCost_upper]

theorem coefficient_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt coefficient ((meanCost + 2 - 3*u + u*(log u-1)^2)/meanCost) u := by
  have hi : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id' u
  have hl := hi.log hu.ne'
  have hd := ((((hasDerivAt_const u (2:ℝ)).sub (hi.div_const 4)).sub
    (((hi.const_mul 3).div_const 2).mul hl)).add ((hi.div_const 2).mul (hl.pow 2))).add
      ((hasDerivAt_const u (11:ℝ)).div (hi.const_mul 12) (by positivity))
  convert hi.add ((hi.mul hd).div_const meanCost) using 1
  · rfl
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hm := meanCost_pos
  field_simp
  ring

private theorem log_small {u : ℝ} (hu : u ∈ Icc (7/3 : ℝ) 3) : (log u-1)^2 ≤ 1/25 := by
  obtain ⟨h1,h2⟩ := hu
  have hp : 0 < u := by linarith
  have hl : 4/5 ≤ log u := by
    rw [le_log_iff_exp_le hp]
    refine le_trans ?_ h1
    refine le_trans (Real.exp_bound' (by norm_num) (by norm_num) (n := 6) (by norm_num)) ?_
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
    norm_num
  have hh : log u ≤ 6/5 := by
    rw [log_le_iff_le_exp hp]
    refine h2.trans (le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 5))
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
    norm_num
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)]

theorem coefficient_antitone : AntitoneOn coefficient (Icc (7/3 : ℝ) 3) := by
  have hp : ∀ u ∈ Icc (7/3 : ℝ) 3, 0 < u := fun u h => by linarith [h.1]
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact fun u h => (coefficient_deriv (hp u h)).continuousAt.continuousWithinAt
  · exact fun u h =>
      (coefficient_deriv (hp u (interior_subset h))).differentiableAt.differentiableWithinAt
  intro u hu
  have h := interior_subset hu
  rw [(coefficient_deriv (hp u h)).deriv]
  apply div_nonpos_of_nonpos_of_nonneg _ meanCost_pos.le
  nlinarith only [h.1, EulerUpper.meanCost_upper,
    mul_le_mul_of_nonneg_left (log_small h) (hp u h).le]

theorem coefficient_truncate {u : ℝ} (hu : u ≤ 3) :
    coefficient u ≤ coefficient (min u (7/3)) := by
  rcases le_total u (7/3) with hl|hl
  · simp [min_eq_left hl]
  rw [min_eq_right hl]
  exact coefficient_antitone ⟨le_rfl,by norm_num⟩ ⟨hl,hu⟩ hl

end
end JacobsthalResearch
