import DotJac20261227.Eq1905Cycles
import Mathlib.Probability.Moments.MGFAnalytic

/-! A true negative-drift tilt on the stopped JOINT duration/reward law.
No independent cost-duration assumption and no quadratic Taylor bound needed. -/
namespace DotJac20261227.Eq1905CycleTilt
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory ENNReal
open OAI.Erdos970 DotJac20261227.Eq1905Cycles
open NumberTheoryLean.CycleCostLower NumberTheoryLean.CostReturnLaw
open NumberTheoryLean.CycleDurationMoments NumberTheoryLean.CycleCostMoments
open NumberTheoryLean.MarkedCycleLaw NumberTheoryLean.PairedCostProcess
open Erdos970Dependency.InvariantCostBound Erdos970Dependency.StateKernelInvariance
open Erdos970Dependency.InvariantDensities
noncomputable section

def drift : ℝ := costMass/(stateMeasure univ).toReal
def increment (κ : ℝ) (x : ℕ × ℝ) : ℝ := x.2 - κ*(x.1:ℝ)

lemma increment_measurable (κ : ℝ) : Measurable (increment κ) := by
  unfold increment
  exact measurable_snd.sub (measurable_const.mul
    ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_fst))

lemma positive_cost : ∀ᵐ x ∂jointCycleLaw, 0 < x.2 := by
  apply (ae_map_iff measurable_snd.aemeasurable (measurableSet_lt measurable_const measurable_id)).mp
  rw [joint_cost_projection]
  exact cycleCostLaw_positive

lemma pull_cost {f : ℝ → ℝ} (hf : Measurable f) (hi : Integrable f cycleCostLaw) :
    Integrable (fun x : ℕ × ℝ => f x.2) jointCycleLaw := by
  rw [←joint_cost_projection] at hi
  exact (integrable_map_measure hf.aestronglyMeasurable measurable_snd.aemeasurable).mp hi

lemma pull_duration {f : ℕ → ℝ} (hi : Integrable f durationLaw) :
    Integrable (fun x : ℕ × ℝ => f x.1) jointCycleLaw := by
  rw [←joint_duration_projection] at hi
  exact (integrable_map_measure (measurable_of_countable f).aestronglyMeasurable
    measurable_fst.aemeasurable).mp hi

lemma duration_integrable : Integrable (fun n : ℕ => (n:ℝ)) durationLaw := by
  refine ⟨(measurable_of_countable _).aestronglyMeasurable,?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun n : ℕ => (Nat.cast_nonneg n : (0:ℝ)≤n)))).mpr
  simpa only [ENNReal.ofReal_natCast,duration_lintegral_eq_occupation] using
    measure_lt_top NumberTheoryLean.CycleOccupation.occupationMeasure univ

theorem mean_increment (κ : ℝ) :
    ∫ x, increment κ x ∂jointCycleLaw =
      (drift-κ)*(∫ n : ℕ,(n:ℝ) ∂durationLaw) := by
  have hc := pull_cost measurable_id Erdos970Dependency.CycleMeanCost.cycle_cost_integrable
  have ht := pull_duration duration_integrable
  simp only [id_eq] at hc
  rw [show (fun x => increment κ x) = (fun x : ℕ×ℝ => x.2 - κ*(x.1:ℝ)) by rfl,
    integral_sub hc (ht.const_mul κ),integral_const_mul]
  have h1 : (∫ x : ℕ×ℝ,x.2 ∂jointCycleLaw) = ∫ z : ℝ,z ∂cycleCostLaw := by
    rw [←joint_cost_projection]
    exact (integral_map (μ:=jointCycleLaw) measurable_snd.aemeasurable (f:=fun z : ℝ => z) measurable_id.aestronglyMeasurable).symm
  have h2 : (∫ x : ℕ×ℝ,(x.1:ℝ) ∂jointCycleLaw) = ∫ n : ℕ,(n:ℝ) ∂durationLaw := by
    rw [←joint_duration_projection,integral_map measurable_fst.aemeasurable (measurable_of_countable (fun n:ℕ => (n:ℝ))).aestronglyMeasurable]
  rw [h1,h2,actual_mean_ratio]
  unfold drift
  ring

lemma mean_duration_pos : 0 < ∫ n : ℕ,(n:ℝ) ∂durationLaw := by
  rw [duration_mean_eq]
  exact div_pos (ENNReal.toReal_pos (ne_of_gt Erdos970Dependency.RegenerationMass.stateMeasure_mass_pos)
    (measure_ne_top _ _)) beta_pos

theorem interior_zero (κ : ℝ) (hk : 0<κ) :
    (0:ℝ) ∈ interior (integrableExpSet (increment κ) jointCycleLaw) := by
  obtain ⟨a,ha,hac⟩ := cycle_cost_exponential_integrable
  obtain ⟨b,hb,hbd⟩ := cycle_duration_exponential_integrable
  have hac' := pull_cost (show Measurable (fun z : ℝ => Real.exp (a*z)) by fun_prop) hac
  have hbd' := pull_duration hbd
  let δ := min a (b/κ)
  have hδ : 0<δ := lt_min ha (div_pos hb hk)
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ) ?_
  intro t ht
  change Integrable (fun x => Real.exp (t*increment κ x)) jointCycleLaw
  apply (hac'.add hbd').mono' ((Real.measurable_exp.comp
    (measurable_const.mul (increment_measurable κ))).aestronglyMeasurable)
  filter_upwards [positive_cost] with x hx
  change ‖Real.exp (t*increment κ x)‖ ≤ Real.exp (a*x.2) + Real.exp (b*(x.1:ℝ))
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hn : 0 ≤ (x.1:ℝ) := Nat.cast_nonneg _
  obtain ⟨ht0,ht1⟩ := ht
  by_cases ht' : 0 ≤ t
  · have hta : t ≤ a := le_trans ht1.le (min_le_left _ _)
    have hp : t*increment κ x ≤ a*x.2 := by
      unfold increment
      nlinarith [mul_nonneg ht' (mul_nonneg hk.le hn),
        mul_le_mul_of_nonneg_right hta hx.le]
    exact le_trans (Real.exp_le_exp.mpr hp) (le_add_of_nonneg_right (Real.exp_pos _).le)
  · have htκ : (-t)*κ ≤ b := (le_div_iff₀ hk).mp
        (le_trans (by linarith : -t ≤ δ) (min_le_right _ _))
    have hp : t*increment κ x ≤ b*(x.1:ℝ) := by
      unfold increment
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ht') hx.le,
        mul_le_mul_of_nonneg_right htκ hn]
    exact le_trans (Real.exp_le_exp.mpr hp) (le_add_of_nonneg_left (Real.exp_pos _).le)

/-- Arbitrarily small positive tilts have true expected factor <1 for
every drift strictly above the actual mean reward per unit time. -/
theorem negative_drift_tilt (κ cap : ℝ) (hk : 0<κ) (hκ : drift<κ) (hcap : 0<cap) :
    ∃ θ : ℝ, 0<θ ∧ θ<cap ∧ Integrable (fun x => Real.exp (θ*increment κ x)) jointCycleLaw ∧
      mgf (increment κ) jointCycleLaw θ < 1 := by
  have hi := interior_zero κ hk
  have hd : HasDerivAt (mgf (increment κ) jointCycleLaw)
      ((drift-κ)*(∫ n : ℕ,(n:ℝ) ∂durationLaw)) 0 := by
    simpa [mean_increment] using hasDerivAt_mgf hi
  have hneg : (drift-κ)*(∫ n : ℕ,(n:ℝ) ∂durationLaw)<0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hκ) mean_duration_pos
  have hs := hd.tendsto_slope_zero_right.eventually_lt_const hneg
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t∈interior (integrableExpSet (increment κ) jointCycleLaw) :=
    mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hi)
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t<cap := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hcap)
  have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  obtain ⟨t,ht⟩ := (hs.and (h1.and (h2.and h3))).exists
  have hint : t ∈ integrableExpSet (increment κ) jointCycleLaw := interior_subset ht.2.1
  refine ⟨t,ht.2.2.2,ht.2.2.1,hint,?_⟩
  have hp := ht.1
  have hz : mgf (increment κ) jointCycleLaw 0=1 := by simp [mgf]
  simp only [smul_eq_mul,zero_add,hz] at hp
  by_contra! hh
  exact (not_lt_of_ge (mul_nonneg (inv_pos.mpr ht.2.2.2).le (sub_nonneg.mpr hh))) hp

end
end DotJac20261227.Eq1905CycleTilt
