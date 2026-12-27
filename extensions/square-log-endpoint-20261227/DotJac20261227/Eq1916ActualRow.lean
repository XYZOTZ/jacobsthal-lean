import OAI.NumberTheory.Jacobsthal.Sieve.AdmittedExponentMarginal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
namespace DotJac20261227.Eq1916ActualRow
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open OAI.Erdos970
open NumberTheoryLean NumberTheoryLean.FiniteHistoryTransport
open NumberTheoryLean.FinitePathMeasures NumberTheoryLean.FinitePathGeometry
open NumberTheoryLean.TransitionKernels NumberTheoryLean.ArrivalKernelGeometry
open NumberTheoryLean.RegeneratingInverseBands NumberTheoryLean.AdmittedHarmonicPaths
open NumberTheoryLean.HarmonicWeightKernel NumberTheoryLean.AdmittedExponentMarginal
noncomputable section

lemma admit_zero (v:ℝ) : admittedHarmonic v 0=harmonicKernel := by
  ext z A hA
  rw [admittedHarmonic,Kernel.restrict_apply' _ _ _ hA]
  have h:arrivalSet v 0=univ := Set.eq_univ_of_forall (currentExponent_pos v)
  simp [h]

lemma exact_recip_cell {a b B:ℝ} (ha:0<a) (hab:a≤b) (hb:b≤B) :
    ErdosPrimeInputs.HarmonicPrefixKernel.kernel 0 B (Ioc a b)=ENNReal.ofReal (Real.log b-Real.log a) := by
  have hsub:Ioc a b⊆Ioc 0 B := fun _ hx => ⟨ha.trans hx.1,hx.2.trans hb⟩
  rw [ErdosPrimeInputs.HarmonicPrefixKernel.kernel_eq_restrict,
    withDensity_apply _ measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr hsub]
  have hcont : ContinuousOn (fun x:ℝ => x⁻¹) (Icc a b) := continuousOn_id.inv₀
    (fun x hx => (ha.trans_le hx.1).ne')
  have hint : IntegrableOn (fun x:ℝ=>x⁻¹) (Ioc a b) :=
    (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hnn : ∀ᵐ x:ℝ ∂volume.restrict (Ioc a b),0≤x⁻¹ := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    exact (inv_pos.mpr (ha.trans hx.1)).le
  rw [←ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  rw [←intervalIntegral.integral_of_le hab]
  simp only [←one_div]
  rw [integral_one_div_of_pos ha (ha.trans_le hab),Real.log_div (ha.trans_le hab).ne' ha.ne']

/-- The one-step marginal of the actual unrestricted harmonic transition
evaluated on a complete original left-open/right-closed cell. The odd
check is exactly x≤r/3 in addition to x≤previousExponent. -/
theorem even_cell {v T a b:ℝ} (s:EvenState) (ha:0<a) (hab:a≤b)
    (hprev:b≤currentExponent v (.inl s,T)) :
    harmonicKernel (.inl s,T) ((currentExponent v) ⁻¹' Ioc a b)=
      ENNReal.ofReal (Real.log b-Real.log a) := by
  have he:=congrArg (fun μ:Measure ℝ => μ (Ioc a b)) (admitted_even_exponent_marginal v T s (ell:=0) le_rfl)
  simp only [admit_zero,Measure.map_apply (currentExponent_measurable _) measurableSet_Ioc] at he
  exact he.trans (exact_recip_cell ha hab hprev)

theorem odd_cell {v T a b:ℝ} (s:OddState) (ha:0<a) (hab:a≤b)
    (hprev:b≤currentExponent v (.inr s,T)) (hodd:3*b≤Real.exp (v-T)) :
    harmonicKernel (.inr s,T) ((currentExponent v) ⁻¹' Ioc a b)=
      ENNReal.ofReal (Real.log b-Real.log a) := by
  have he:=congrArg (fun μ:Measure ℝ => μ (Ioc a b)) (admitted_odd_exponent_marginal v T s (ell:=0) le_rfl)
  simp only [admit_zero,Measure.map_apply (currentExponent_measurable _) measurableSet_Ioc] at he
  apply he.trans (exact_recip_cell ha hab ?_)
  change b≤Real.exp (v-T)/(max 2 (s.val-1)+1)
  rcases le_total 2 (s.val-1) with h|h
  · rw [max_eq_right h,sub_add_cancel]
    exact hprev
  · rw [max_eq_left h]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2+1)).mpr
    linarith

end
end DotJac20261227.Eq1916ActualRow