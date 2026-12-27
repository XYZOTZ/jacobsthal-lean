import OAI.NumberTheory.Jacobsthal.Estimates.SourceLargePairBound

open Filter
open OAI.Erdos970
open OAI.Erdos970.ErdosHyperbolaError
open OAI.Erdos970.ErdosHyperbolaWeighted
open OAI.Erdos970.ErdosVarianceLargeScale

namespace DotJac20261227.Eq1962TameFactor

/-- Uniform slow-factor estimate under explicit R-scales, not a fixed z^alpha
    lower bound for R. Actual pinned divisor-log subpower controls the factor. -/
theorem eventual_tame_factor :
    ∀ᶠ R : ℝ in atTop, 1 < R ∧
      ∀ N T0 : ℕ, 1 ≤ N → (N : ℝ) ≤ R ^ ((101 : ℝ)/100) →
        (T0 : ℝ) ≤ R ^ ((1 : ℝ)/100) →
        0 ≤ slowHyperbolaFactor N T0 ∧
        slowHyperbolaFactor N T0 ≤ R ^ ((1 : ℝ)/100) := by
  obtain ⟨A, hA, hdiv⟩ := divisor_log_square_subpower 3
    (by norm_num : (0 : ℝ) < 1/1000)
  have hconst :
      ∀ᶠ R : ℝ in atTop, completionConstant * A ≤ R ^ ((3 : ℝ)/1000) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3/1000)).eventually_ge_atTop _
  filter_upwards [hconst, eventually_gt_atTop (1 : ℝ)] with R hC hR
  refine ⟨hR, ?_⟩
  intro N T0 hN hNR hTR
  have hR0 : 0 < R := by linarith
  have hc : 0 < completionConstant := completionConstant_pos
  have hn : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  refine ⟨?_, ?_⟩
  · unfold slowHyperbolaFactor
    positivity
  have hNp : (N : ℝ) ^ ((1 : ℝ)/1000) ≤ R ^ ((1 : ℝ)/500) := by
    have hNR2 : (N : ℝ) ≤ R ^ (2 : ℝ) :=
      hNR.trans (Real.rpow_le_rpow_of_exponent_le hR.le (by norm_num))
    calc
      _ ≤ (R ^ (2 : ℝ)) ^ ((1 : ℝ)/1000) :=
        Real.rpow_le_rpow hn hNR2 (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hR0.le]; norm_num
  have ht : Real.sqrt (T0 : ℝ) ≤ R ^ ((1 : ℝ)/200) := by
    calc
      _ ≤ Real.sqrt (R ^ ((1 : ℝ)/100)) := Real.sqrt_le_sqrt hTR
      _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hR0.le]; norm_num
  have hD : (N.divisors.card : ℝ)^3 * (Real.log (2*(N : ℝ)))^2 ≤
      A * (N : ℝ)^((1 : ℝ)/1000) := hdiv N hN
  calc
    slowHyperbolaFactor N T0 =
        completionConstant *
          ((N.divisors.card : ℝ)^3 * (Real.log (2*(N : ℝ)))^2) *
          Real.sqrt (T0 : ℝ) := by unfold slowHyperbolaFactor; ring
    _ ≤ completionConstant * (A*(N : ℝ)^((1 : ℝ)/1000)) * Real.sqrt (T0 : ℝ) :=
       mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD hc.le)
         (Real.sqrt_nonneg _)
    _ = ((completionConstant*A)*(N : ℝ)^((1 : ℝ)/1000))*Real.sqrt (T0 : ℝ) := by ring
    _ ≤ (R^((3 : ℝ)/1000)*R^((1 : ℝ)/500))*R^((1 : ℝ)/200) :=
       mul_le_mul (mul_le_mul hC hNp (Real.rpow_nonneg hn _) (by positivity))
         ht (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by rw [← Real.rpow_add hR0, ← Real.rpow_add hR0]; norm_num

#print axioms eventual_tame_factor
end DotJac20261227.Eq1962TameFactor

