import DotJac20261227.Eq1905CycleTilt
import DotJac20261227.Eq1905RawCycle

/-! An actual stopped-chain Chernoff bound for completed cycles, retaining
the trajectory-dependent cost of each return and its exact duration. -/
namespace DotJac20261227.Eq1905Completed
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory ENNReal
open OAI.Erdos970 DotJac20261227.Eq1905Cycles DotJac20261227.Eq1905CycleTilt
open NumberTheoryLean.CostReturnLaw NumberTheoryLean.MarkedCycleLaw NumberTheoryLean.PairedCostProcess
open NumberTheoryLean.CycleDurationMoments
noncomputable section

def tilt (κ θ : ℝ) (x : ℕ×ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (θ*increment κ x))
lemma tilt_measurable (κ θ : ℝ) : Measurable (tilt κ θ) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (increment_measurable κ)))

theorem actual_tilt_lintegral (κ θ : ℝ)
    (hi : Integrable (fun x => Real.exp (θ*increment κ x)) jointCycleLaw)
    (z : OddCost) (hz : z ∈ returnSet) :
    (∫⁻ y, tilt κ θ (y.1,y.2.2-z.2) ∂markedReturnLaw z) =
      ENNReal.ofReal (mgf (increment κ) jointCycleLaw θ) := by
  rw [joint_increment_integral z hz (tilt_measurable κ θ)]
  exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun x => (Real.exp_pos _).le))).symm

/-- Actual probability of total strictly centered reward > b after k complete
returns; the running threshold accounts for every observed return increment. -/
def excessMass (κ : ℝ) : ℕ → ℝ → OddCost → ℝ≥0∞
  | 0, b, _ => if b<0 then 1 else 0
  | k+1, b, z => ∫⁻ y, excessMass κ k (b-increment κ (y.1,y.2.2-z.2)) y.2 ∂markedReturnLaw z

theorem completed_chernoff (κ θ : ℝ) (hθ : 0<θ)
    (hi : Integrable (fun x => Real.exp (θ*increment κ x)) jointCycleLaw)
    (hm : mgf (increment κ) jointCycleLaw θ ≤ 1) (k : ℕ) :
    ∀ b : ℝ, ∀ z∈returnSet, excessMass κ k b z ≤ ENNReal.ofReal (Real.exp (-θ*b)) := by
  induction k with
  | zero =>
    intro b z hz
    by_cases hb : b<0
    · simp only [excessMass,hb,↓reduceIte]
      rw [←ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (by linarith) hb.le))
    · simp [excessMass,hb]
  | succ k ih =>
    intro b z hz
    unfold excessMass
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (-θ*b))*tilt κ θ (y.1,y.2.2-z.2) ∂markedReturnLaw z := by
        apply lintegral_mono_ae
        filter_upwards [markedReturnLaw_ae_regeneration z] with y hy
        apply le_trans (ih _ y.2 hy)
        unfold tilt
        rw [←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add]
        apply le_of_eq
        congr 2
        ring
      _ = ENNReal.ofReal (Real.exp (-θ*b))*ENNReal.ofReal (mgf (increment κ) jointCycleLaw θ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,actual_tilt_lintegral κ θ hi z hz]
      _ ≤ _ := by
        exact mul_le_of_le_one_right zero_le (by simpa using ENNReal.ofReal_le_ofReal hm)

/-- Uniform exponentially small upper tail for actual completed-cycle
deviations for every strictly larger mean rate; all its moments are proven
on the real pinned return law. -/
theorem completed_exponential (κ cap : ℝ) (hk : 0<κ) (hκ : drift<κ) (hc : 0<cap) :
    ∃ θ : ℝ, 0<θ ∧ θ<cap ∧ ∀ k b, ∀ z∈returnSet,
      excessMass κ k b z ≤ ENNReal.ofReal (Real.exp (-θ*b)) := by
  obtain ⟨θ,hθ,hcap,hi,hm⟩ := negative_drift_tilt κ cap hk hκ hc
  exact ⟨θ,hθ,hcap,fun k => completed_chernoff κ θ hθ hi hm.le k⟩

end
end DotJac20261227.Eq1905Completed
