import DotJac20261227.SelbergAsymptotic177
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Complex.ExponentialBounds

namespace DotJac20261227.SelbergUpperTwo177
open OddPrimeProduct177 SelbergAsymptotic177
open OAI.Erdos970.NumberTheoryLean
noncomputable section

/-- Weak pinned γ≤2/3 and e≤2.72 already imply exp γ<1.95. -/
theorem exp_gamma_lt {γ : ℝ} (hγ : γ≤2/3) (he : Real.exp 1≤272/100) : Real.exp γ < 195/100 := by
  have hp : (Real.exp γ)^3 = Real.exp (3*γ) := by
    calc
      _ = Real.exp γ * Real.exp γ * Real.exp γ := by ring
      _ = Real.exp (γ+γ+γ) := by rw [Real.exp_add,Real.exp_add]
      _ = _ := congrArg Real.exp (by ring)
  have hp1 : Real.exp (2:ℝ) = (Real.exp 1)^2 := by
    calc
      _ = Real.exp (1+1) := congrArg Real.exp (by norm_num)
      _ = _ := by rw [Real.exp_add,pow_two]
  have hpow : (Real.exp γ)^3≤(272/100:ℝ)^2 := by
    rw [hp]
    calc
      _ ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := by
        rw [hp1]
        exact pow_le_pow_left₀ (Real.exp_pos _).le he 2
  by_contra h
  have hh := pow_le_pow_left₀ (by norm_num : 0≤(195/100:ℝ)) (le_of_not_gt h) 3
  norm_num at hh hpow
  linarith

/-- Numeric recombination; gamma bound supplied by the pinned mathlib
numeric theorem in the final audit. Uniform in all P, J≥P² and residues. -/
theorem actual_upper_lt_1999_from_numeric
    (hγ : Real.eulerMascheroniConstant≤2/3) (he : Real.exp 1≤272/100) :
    ∃ P₀ : ℝ, ∀ P J : ℕ, P₀≤(P:ℝ) → P^2≤J → ∀ residue : ℕ→ℕ,
      ((LargePrimeDeletion.cutoffSurvivors J (P-1) residue).card:ℝ)≤
        (1999/1000)*(J:ℝ)*primeBase P := by
  obtain ⟨P₀,hP₀⟩ := uniform_upper_budget (b:=49/50) (δ:=1/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨P₀,?_⟩
  intro P J hP hJ residue
  refine (hP₀ P J hP hJ residue).trans ?_

  have hnum := exp_gamma_lt hγ he
  have hcoeff : 1/((49/50)*(1-1/1000)*Real.exp (-Real.eulerMascheroniConstant))+1/1000≤(1999/1000:ℝ) := by
    rw [Real.exp_neg]
    have heq : 1/((49/50)*(1-1/1000)*(Real.exp Real.eulerMascheroniConstant)⁻¹) =
        Real.exp Real.eulerMascheroniConstant / ((49/50)*(1-1/1000)) := by
      field_simp [(Real.exp_pos Real.eulerMascheroniConstant).ne']
    rw [heq]
    norm_num at hnum ⊢
    linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (by positivity)) (primeBase_pos P).le

/-- Actual factor-two upper sieve, with both numeric facts from pinned Mathlib. -/
theorem actual_upper_lt_1999 :
    ∃ P₀ : ℝ, ∀ P J : ℕ, P₀≤(P:ℝ) → P^2≤J → ∀ residue : ℕ→ℕ,
      ((LargePrimeDeletion.cutoffSurvivors J (P-1) residue).card:ℝ)≤
        (1999/1000)*(J:ℝ)*primeBase P := by
  apply actual_upper_lt_1999_from_numeric Real.eulerMascheroniConstant_lt_two_thirds.le
  exact Real.exp_one_lt_d9.le.trans (by norm_num)

/-- The weaker integer-interval two-factor form, with no extra assumptions. -/
theorem actual_upper_two :
    ∃ P₀ : ℝ, ∀ P J : ℕ, P₀≤(P:ℝ) → P^2≤J → ∀ residue : ℕ→ℕ,
      ((LargePrimeDeletion.cutoffSurvivors J (P-1) residue).card:ℝ)≤
        2*(J:ℝ)*primeBase P := by
  obtain ⟨P₀,h⟩ := actual_upper_lt_1999
  refine ⟨P₀,?_⟩
  intro P J hP hJ residue
  exact (h P J hP hJ residue).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (1999/1000:ℝ)≤2) (by positivity : 0≤(J:ℝ))) (primeBase_pos P).le)

#print axioms actual_upper_lt_1999
#print axioms actual_upper_two
#print axioms exp_gamma_lt
#print axioms actual_upper_lt_1999_from_numeric
end
end DotJac20261227.SelbergUpperTwo177






