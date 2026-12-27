import DotJac20261227.Eq1962LargePair
import DotJac20261227.Eq1962TameFactor

open Filter
open OAI.Erdos970
open OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.ErdosPrimeInputs.PrimeProductOmissions
open OAI.Erdos970.ErdosHyperbolaError
open OAI.Erdos970.ErdosVarianceLargeCount
open OAI.Erdos970.ErdosVarianceLargeScale
open DotJac20261227.Eq1962LargePair
open DotJac20261227.Eq1962TameFactor

namespace DotJac20261227.Eq1962UniformRectangle

/-- Actual prime-source-pair count on all congruence restricted rectangles
of real widths U≤R, V≤3H. The threshold is independent of every discrete
parameter. All analytic constants and slow-factor budgets are supplied by
the pinned proven statements, not by input hypotheses. -/
theorem uniform_rectangle :
    ∃ C R0 : ℝ, 0 < C ∧ 1 < R0 ∧
      ∀ R : ℝ, R0 ≤ R →
      ∀ H T0 T1 : ℕ, 2 ≤ H → 0 < T0 → 0 < T1 →
      Squarefree T0 → (∀ t : ℕ, t.Prime → t ∣ T0 → t ∣ H) →
      T1.Coprime (H*T0) →
      R^((4:ℝ)/5) ≤ ((H*T0:ℕ):ℝ) →
      ((H*T0:ℕ):ℝ) ≤ R^((101:ℝ)/100) →
      (T0:ℝ) ≤ R^((1:ℝ)/100) →
      ∀ C0 k0 p0 p1 m1 : ℤ, Int.gcd C0 (H:ℤ) = 1 →
        Int.gcd p0 (T0:ℤ) = 1 → Int.gcd p1 (T1:ℤ) = 1 →
      ∀ x0 x1 y0 y1 : ℝ, x0 ≤ x1 → y0 ≤ y1 →
        x1-x0 ≤ R → y1-y0 ≤ 3*(H:ℝ) →
      ∀ lcI rcI lcJ rcJ : Bool,
        ((primePairs H T0 T1 C0 k0 p0 p1 m1 x0 x1 y0 y1 lcI rcI lcJ rcJ
          (cutoff R)).card : ℝ) ≤
          C*(x1-x0)/((patternCard T0 T1:ℝ)*Real.log R) +
          (3/2)*R^((9:ℝ)/10) := by
  obtain ⟨C, v0, hC, hv0, hmain⟩ := main_three
  have hcut : ∀ᶠ R : ℝ in atTop, v0 ≤ cutoff R := by
    unfold cutoff
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4800240)).eventually_ge_atTop v0
  have hev : ∀ᶠ R : ℝ in atTop,
      (1 < R ∧ 1+Real.log (R^((1:ℝ)/10)) ≤ 2*R^((1:ℝ)/20) ∧
        8 ≤ R^((1:ℝ)/40)) ∧
      (1 < R ∧ ∀ N T0 : ℕ, 1 ≤ N → (N:ℝ) ≤ R^((101:ℝ)/100) →
        (T0:ℝ) ≤ R^((1:ℝ)/100) → 0 ≤ slowHyperbolaFactor N T0 ∧
        slowHyperbolaFactor N T0 ≤ R^((1:ℝ)/100)) ∧
      v0 ≤ cutoff R := by
    filter_upwards [eventual_large_error_budgets, eventual_tame_factor, hcut]
      with R hb ht hv
    exact ⟨hb, ht, hv⟩
  obtain ⟨B, hB⟩ := eventually_atTop.mp hev
  refine ⟨4800240*C, max B 2, by positivity, ?_, ?_⟩
  · have h : (2:ℝ) ≤ max B 2 := le_max_right _ _
    linarith
  intro R hR H T0 T1 hH hT0 hT1 hSF hsupport hT1N hNlo hNhi hT C0 k0 p0 p1 m1 hC0 hp0 hp1 x0 x1 y0 y1 hx hy hU
    hV lcI rcI lcJ rcJ
  obtain ⟨hb, ht, hv⟩ := hB R ((le_max_left B 2).trans hR)
  have hH0 : 0 < H := by omega
  have hN : 1 ≤ H*T0 := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hH0.ne' hT0.ne')
  have hT0H := source_restriction_divides H T0 hH0 hSF hsupport
  obtain ⟨hFlow, hF⟩ := ht.2 (H*T0) T0 hN hNhi hT
  have hrect := finite_rectangle C v0 hmain hv0 R hb.1 hv
    H T0 T1 hH hT0 hT1 hSF hsupport hT0H hT1N
    C0 k0 p0 p1 m1 hC0 hp0 hp1 x0 x1 y0 y1 hx hy hU hV
    hNlo hNhi hFlow hF hb.2.1 hb.2.2 lcI rcI lcJ rcJ
  have hR0 : 0 < R := by linarith [hb.1]
  have hlog : Real.log R ≠ 0 := (Real.log_pos hb.1).ne'
  rw [cutoff_log R hR0] at hrect
  have heq : C*(x1-x0)/((patternCard T0 T1:ℝ)*(Real.log R/4800240)) =
      (4800240*C)*(x1-x0)/((patternCard T0 T1:ℝ)*Real.log R) := by
    by_cases hp : (patternCard T0 T1:ℝ) = 0
    · simp [hp]
    · field_simp [hp, hlog]
  rw [heq] at hrect
  exact hrect

#print axioms uniform_rectangle

end DotJac20261227.Eq1962UniformRectangle


