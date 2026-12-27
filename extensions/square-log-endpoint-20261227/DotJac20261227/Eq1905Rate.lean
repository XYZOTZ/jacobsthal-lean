import DotJac20261227.Eq1905GrowingRaw
import DotJac20261227.Eq1905Parity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The actual raw event and the additive slack from the manuscript. -/
namespace DotJac20261227.Eq1905Rate
open Filter Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal
open OAI.Erdos970 NumberTheoryLean.FinitePathMeasures Erdos970Dependency.MarkedVisits
open DotJac20261227.Eq1905Growing DotJac20261227.Eq1905GrowingRaw DotJac20261227.Eq1905Parity
noncomputable section

theorem actual_raw_chernoff (κ θ μ δ : ℝ) (ht : 0≤θ) (n : ℕ) (z : CostState) :
    (costKernel^n) z (upperDeviation z μ δ n) ≤
      ENNReal.ofReal (Real.exp (-θ*(δ-(κ-μ)*(n:ℝ)))) * rawW κ θ n z := by
  let P := (costKernel^n) z
  let E := upperDeviation z μ δ n
  have hE : MeasurableSet E := upperDeviation_measurable ..
  calc
    _ = ∫⁻ y, E.indicator (fun _ => (1:ℝ≥0∞)) y ∂P := by
      rw [lintegral_indicator hE]; simp [P,E]
    _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (-θ*(δ-(κ-μ)*(n:ℝ)))) * rawWeight κ θ n z y ∂P := by
      apply lintegral_mono
      intro y
      by_cases hy : y∈E
      · rw [Set.indicator_of_mem hy]
        change 1 ≤ ENNReal.ofReal (Real.exp (-θ*(δ-(κ-μ)*(n:ℝ)))) * ENNReal.ofReal (Real.exp (θ*(y.2-z.2-κ*(n:ℝ))))
        rw [←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add,←ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        apply Real.one_le_exp
        change z.2+μ*(n:ℝ)+δ<y.2 at hy
        have hj : 0≤y.2-z.2-μ*(n:ℝ)-δ := by linarith
        nlinarith [mul_nonneg ht hj]
      · simp [hy]
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; rfl

theorem horizon_drift_margin {v ε μ : ℝ} {n : ℕ} (hv : 1≤v) (he : 0<ε)
    (hn : (n:ℝ) ≤ 100*v+1) :
    ε*v-((μ+ε/202)-μ)*(n:ℝ) ≥ ε*v/2 := by
  have hnn : (n:ℝ) ≤ 101*v := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hnn he.le]

/-- The union over every actual raw window costs only the polynomial factor.
The input is specifically an ordinary single-endpoint MGF on a fixed compact
starting strip, not a pathwise/tail assumption. -/
theorem actual_all_windows_of_compact_mgf {N : ℕ} (past : RawHistory 0)
    (μ ε θ v : ℝ) (H : ℝ≥0∞) (hμ : 0<μ) (he : 0<ε) (ht : 0<θ) (hv : 1≤v)
    (hN : (N:ℝ)≤100*v+1)
    (hmg : ∀ n≤N, ∀ z : CostState, stateRatio z.1 ≤ 1+μ⁻¹ →
       rawW (μ+ε/202) θ n z ≤ H) :
    rawExtension 0 N past (⋃ a : Finset.Iic N, ⋃ b : Finset.Iic N, badWindow a b μ (ε*v)) ≤
      ((N+1:ℕ):ℝ≥0∞)^2 * (ENNReal.ofReal (Real.exp (-θ*(ε*v/2))) * H) := by
  apply actual_all_windows past μ (ε*v) _ hμ (mul_nonneg he.le (by linarith))
  intro n hn z hz
  apply (actual_raw_chernoff (μ+ε/202) θ μ (ε*v) ht.le n z).trans
  apply mul_le_mul _ (hmg n hn z hz) zero_le zero_le
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ht.le)
  exact horizon_drift_margin hv he ((by exact_mod_cast hn : (n:ℝ)≤N).trans hN)

end
end DotJac20261227.Eq1905Rate
