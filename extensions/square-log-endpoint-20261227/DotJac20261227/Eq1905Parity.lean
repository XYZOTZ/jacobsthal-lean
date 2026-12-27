import DotJac20261227.Eq1905Growing
import OAI.NumberTheory.Jacobsthal.Paths.CostPrefixTransport

/-! Transfer pair-step tilted moments to odd and even raw horizons. -/
namespace DotJac20261227.Eq1905Parity
open Filter Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal
open OAI.Erdos970
open NumberTheoryLean.TransitionKernels NumberTheoryLean.FinitePathGeometry NumberTheoryLean.FinitePathMeasures
open NumberTheoryLean.PairedCostProcess NumberTheoryLean.PairedCostGrouping NumberTheoryLean.CostPrefixTransport
noncomputable section

/-- Every even raw power is exactly a pushforward of the paired power. -/
theorem raw_even_power (n : ℕ) (z : OddCost) :
    ((pairedCostKernel^n) z).map embedOdd=(costKernel^(2*n)) (embedOdd z) := by
  induction n generalizing z with
  | zero =>
    change (Measure.dirac z).map embedOdd=Measure.dirac (embedOdd z)
    exact Measure.map_dirac' embedOdd_measurable z
  | succ n ih =>
    apply Measure.ext_of_lintegral
    intro f hf
    rw [lintegral_map hf embedOdd_measurable]
    have hq : pairedCostKernel^(n+1)=(pairedCostKernel^n) ∘ₖ pairedCostKernel := pow_succ _ _
    have hp : costKernel^(2*(n+1))=(costKernel^(2*n)) ∘ₖ (costKernel^2) := by
      rw [Nat.mul_succ,pow_add]; rfl
    rw [hq,Kernel.lintegral_comp _ _ _ (g:=fun y => f (embedOdd y)) (hf.comp embedOdd_measurable),hp,Kernel.lintegral_comp _ _ _ hf,
      ←pairedCost_full_grouping z,lintegral_map (show Measurable (fun y => ∫⁻ t,f t ∂(costKernel^(2*n)) y) from
        hf.lintegral_kernel) embedOdd_measurable]
    apply lintegral_congr
    intro y
    rw [←ih y,lintegral_map hf embedOdd_measurable]

def rawWeight (κ θ : ℝ) (n : ℕ) (z y : CostState) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (θ*(y.2-z.2-κ*(n:ℝ))))
def rawW (κ θ : ℝ) (n : ℕ) (z : CostState) : ℝ≥0∞ :=
  ∫⁻ y, rawWeight κ θ n z y ∂(costKernel^n) z
lemma raw_weight_measurable (κ θ : ℝ) (n : ℕ) (z : CostState) : Measurable (rawWeight κ θ n z) := by
  unfold rawWeight; fun_prop

theorem raw_last_step (κ θ : ℝ) (hk : 0≤κ) (ht : 0≤θ) (n : ℕ) (z : CostState) :
    rawW κ θ (n+1) z ≤ ENNReal.ofReal (Real.exp (θ*Real.log 3))*rawW κ θ n z := by
  have hp : costKernel^(n+1)=costKernel ∘ₖ (costKernel^n) := pow_succ' _ _
  rw [rawW,hp,Kernel.lintegral_comp _ _ _ (raw_weight_measurable ..),rawW,
      ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  calc
    _ ≤ ∫⁻ _t,ENNReal.ofReal (Real.exp (θ*Real.log 3))*rawWeight κ θ n z y ∂costKernel y := by
      apply lintegral_mono_ae
      filter_upwards [costKernel_cost_bounds y] with t ht'
      unfold rawWeight
      rw [←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith [mul_nonneg ht hk, mul_le_mul_of_nonneg_left ht'.2 ht]
    _ = _ := by simp

end
end DotJac20261227.Eq1905Parity
