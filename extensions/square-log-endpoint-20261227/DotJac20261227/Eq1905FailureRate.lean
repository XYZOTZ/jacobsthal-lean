import DotJac20261227.Eq1905Manuscript
namespace DotJac20261227.Eq1905FailureRate
open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Topology
open OAI.Erdos970 NumberTheoryLean.FinitePathMeasures Erdos970Dependency.MarkedVisits
open Eq1905CycleTilt Eq1905Manuscript
noncomputable section

/-- Choose an actual common failure envelope `q=v^(-15)` for every
initial past, at the original horizon, once v is sufficiently large. -/
theorem manuscript_polynomial_failure (ε : ℝ) (he : 0<ε) :
    ∀ᶠ v : ℝ in atTop, ∀ past : RawHistory 0,
      let N := ⌈100*v⌉₊
      (rawExtension 0 N past (⋃ a : Finset.Iic N, ⋃ b : Finset.Iic N,
        badCostWindow a b drift (ε*v))).toReal ≤ (v^15)⁻¹ := by
  obtain ⟨c,C,hc,hC,hprob⟩ := equation1905_invariant_drift ε he
  let K := max 1 C
  have hK : 0<K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h : ∀ᶠ v : ℝ in atTop, ‖v^15‖ ≤ K⁻¹ * ‖Real.exp (c*v)‖ :=
    (isLittleO_pow_exp_pos_mul_atTop 15 hc).bound (inv_pos.mpr hK)
  filter_upwards [hprob,h,eventually_ge_atTop (1:ℝ)] with v hp hv hv1
  intro past
  have hvpos : 0<v := lt_of_lt_of_le zero_lt_one hv1
  have hp15 : 0<v^15 := pow_pos hvpos _
  have h1 : v^15 ≤ K⁻¹ * Real.exp (c*v) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg hp15.le,abs_of_pos (Real.exp_pos _)] using hv
  have h2 : K*(v^15) ≤ Real.exp (c*v) := by
    calc
      _ ≤ K*(K⁻¹*Real.exp (c*v)) := mul_le_mul_of_nonneg_left h1 hK.le
      _ = _ := by rw [←mul_assoc,mul_inv_cancel₀ hK.ne',one_mul]
  have h3 : C*(v^15) ≤ Real.exp (c*v) :=
    (mul_le_mul_of_nonneg_right (le_max_right 1 C) hp15.le).trans h2
  apply (hp past).trans
  change C*Real.exp (-c*v) ≤ (v^15)⁻¹
  rw [neg_mul,Real.exp_neg]
  have h4 : 0<Real.exp (c*v) := Real.exp_pos _
  have h5 : C / Real.exp (c*v) ≤ (1:ℝ)/(v^15) := (div_le_div_iff₀ h4 hp15).mpr (by simpa [one_mul] using h3)
  simpa only [div_eq_mul_inv,one_mul] using h5

end
end DotJac20261227.Eq1905FailureRate
