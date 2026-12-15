import JacobsthalResearch.Terminal
import OAI.NumberTheory.Jacobsthal.Estimates.StandardBoundaryCoefficient

open Real Filter Set MeasureTheory
open scoped Topology
open OAI.Erdos970 NumberTheoryLean FinitePathGeometry PrimeHistories
open ReferenceBenchmarkDecay NormalizedDeficits BuchstabBridge
open Erdos970Dependency.StandardBoundary

namespace JacobsthalResearch
noncomputable section

def basePayoff : Side → ℝ → ℝ
  | .even, r => lowerDeficit (max 1 (r/2))
  | .odd, r => upperDeficit (max 1 (r/2))

theorem base_cont (i : Side) : Continuous (basePayoff i) := by
  cases i with
  | even => exact lowerDeficit_continuous.comp (continuous_const.max (continuous_id.div_const 2))
  | odd =>
    exact upperDeficit_continuousOn.comp_continuous
      (continuous_const.max (continuous_id.div_const 2)) (fun x => le_max_left (1:ℝ) (x/2))

theorem base_pos (i : Side) (r : ℝ) : 0 < basePayoff i r := by
  have h := deficits_pos (le_max_left 1 (r/2))
  cases i
  · exact h.1
  · exact h.2

theorem base_exp (i : Side) (r : ℝ) :
    |basePayoff i r| ≤ sieveA * exp 3 * exp (-(1/2:ℝ) * r) := by
  let s := max 1 (r/2)
  have hs : 1 ≤ s := le_max_left _ _
  have hr : r/2 ≤ s := le_max_right _ _
  have h := deficits_pos hs
  rw [abs_of_pos (base_pos i r)]
  calc
    _ ≤ gap s := by
      rw [← deficit_sum]
      cases i
      · exact le_add_of_nonneg_right h.2.le
      · exact le_add_of_nonneg_left h.1.le
    _ ≤ sieveA * Dickman.rho (s - 1) := gap_le_rho hs
    _ ≤ sieveA * (exp 2 * exp (-(s-1))) :=
      mul_le_mul_of_nonneg_left (rho_exp_bound (by linarith)) sieveA_pos.le
    _ ≤ _ := by
      rw [mul_assoc sieveA (exp 3), ← exp_add, ← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) sieveA_pos.le

def evenPart (r : ℝ) := r*(r/2-2)*basePayoff .even r
def oddPart (r : ℝ) := (r^2/2-2*r+2)*basePayoff .odd r

theorem double_substitution (a b : ℝ) (hab : b = 2*(a+1)) (g f : ℝ → ℝ)
    (he : ∀ x ∈ Ioi a, 2 * g (2*(x+1)) = f x)
    (hi : IntegrableOn f (Ioi a)) :
    IntegrableOn g (Ioi b) ∧ (∫ r in Ioi b, g r) = ∫ x in Ioi a, f x := by
  have hd : ∀ x ∈ Ioi a, HasDerivWithinAt (fun y : ℝ => 2*(y+1)) 2 (Ioi a) x := by
    intro x _
    simpa only [mul_one] using (((hasDerivAt_id' x).add_const 1).const_mul 2).hasDerivWithinAt
      (s := Ioi a)
  have hinj : InjOn (fun y : ℝ => 2*(y+1)) (Ioi a) := fun x _ y _ h => by linarith
  have him : (fun y : ℝ => 2*(y+1)) '' Ioi a = Ioi b := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact show b < 2*(y+1) by linarith [show a < y from hy]
    · intro hx
      exact ⟨x/2-1, show a < x/2-1 by linarith [show b < x from hx], by ring⟩
  have hint := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj g
  have heq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj g
  simp only [him, abs_of_pos (by norm_num : (0:ℝ)<2), smul_eq_mul] at hint heq
  exact ⟨hint.mpr (hi.congr_fun (fun x hx => (he x hx).symm) measurableSet_Ioi),
    heq.trans (setIntegral_congr_fun measurableSet_Ioi he)⟩

theorem base_integrals :
    IntegrableOn evenPart (Ioi 4) ∧ IntegrableOn oddPart (Ioi 2) ∧
    (∫ r in Ioi 4, evenPart r) + (∫ r in Ioi 2, oddPart r) = 4 * (8/3) := by
  have he := double_substitution 1 4 (by norm_num) evenPart
    (fun x => 4*((x^2-1)*(1-LinearSieveFunctions.f sieveA (x+1)))) (by
      intro x hx
      have hx1 : 1 < x := hx
      rw [evenPart, basePayoff, max_eq_right (by linarith), show 2*(x+1)/2 = x+1 by ring,
        lowerDeficit]
      ring) (standard_coefficient_integrable.1.const_mul 4)
  have ho := double_substitution 0 2 (by norm_num) oddPart
    (fun x => (-4)*(x^2*(1-LinearSieveFunctions.F sieveA (x+1)))) (by
      intro x hx
      have hx1 : 0 < x := hx
      rw [oddPart, basePayoff, max_eq_right (by linarith), show 2*(x+1)/2 = x+1 by ring,
        upperDeficit]
      ring) (standard_coefficient_integrable.2.const_mul (-4))
  refine ⟨he.1,ho.1,?_⟩
  rw [he.2, ho.2, integral_const_mul, integral_const_mul]
  linarith only [literal_standard_coefficient]

end
end JacobsthalResearch
