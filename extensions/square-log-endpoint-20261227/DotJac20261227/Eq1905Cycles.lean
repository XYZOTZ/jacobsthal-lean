import OAI.NumberTheory.Jacobsthal.Renewal.RegenerationBandBounds

/-! Exact stopped-cycle bridge for (1905). Uses the already pinned killed,
first-return and marked-return kernels. Duration and cost are kept jointly;
no independence between them within a cycle is assumed. -/
namespace DotJac20261227.Eq1905Cycles
open Filter Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal BigOperators
open OAI.Erdos970
open NumberTheoryLean.TransitionKernels NumberTheoryLean.PairedCostProcess
open NumberTheoryLean.CostReturnLaw NumberTheoryLean.RegenerationTails
open NumberTheoryLean.CycleRegeneration NumberTheoryLean.MarkedCycleLaw
open NumberTheoryLean.CycleDurationMoments NumberTheoryLean.CycleOccupation
open Erdos970Dependency.ActualCycleOccupation Erdos970Dependency.StateKernelInvariance
open Erdos970Dependency.InvariantDensities Erdos970Dependency.InvariantCostBound
noncomputable section

lemma firstReturn_translation (z : OddCost) (a : ℝ) (n : ℕ) :
    (firstReturn n z).map (shiftCost a) = firstReturn n (shiftCost a z) := by
  have h := (shift_commutes_firstReturn a n).eq
  change shiftKernel a ∘ₖ firstReturn n = firstReturn n ∘ₖ shiftKernel a at h
  rw [shiftKernel, Kernel.deterministic_comp_eq_map, Kernel.comp_deterministic_eq_comap] at h
  have hz := congrArg (fun K : Kernel OddCost OddCost => K z) h
  rwa [Kernel.map_apply _ (shiftCost_measurable a), Kernel.comap_apply] at hz

lemma firstReturn_increment_law (s : OddState) (hs : s.1≤3) (T : ℝ) (n : ℕ) :
    (firstReturn n (s,T)).map (shiftCost (-T)) = firstReturn n (regenerationState,0) := by
  rw [firstReturn_regeneration n s hs T, firstReturn_translation]
  congr 1
  simp [shiftCost]

def markedShift (a : ℝ) (x : MarkedReturn) : MarkedReturn := (x.1,shiftCost a x.2)

lemma markedShift_measurable (a : ℝ) : Measurable (markedShift a) :=
  measurable_fst.prodMk ((shiftCost_measurable a).comp measurable_snd)

/-- The complete joint marked law (duration, next regenerative ratio, cost
increment) is constant at every regenerative start. -/
theorem marked_increment_law (s : OddState) (hs : s.1≤3) (T : ℝ) :
    (markedReturnLaw (s,T)).map (markedShift (-T)) = markedCycleLaw := by
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF (markedShift_measurable (-T)), markedCycleLaw,
    markedReturnLaw, Kernel.sum_apply, lintegral_sum_measure,
    Kernel.sum_apply, lintegral_sum_measure]
  apply tsum_congr
  intro n
  rw [firstMarkedReturn, Kernel.map_apply _ (markReturn_measurable n),
    Kernel.map_apply _ (markReturn_measurable n),
    lintegral_map (f:=fun x : MarkedReturn => F (markedShift (-T) x))
      (hF.comp (markedShift_measurable (-T))) (markReturn_measurable n),
    lintegral_map hF (markReturn_measurable n)]
  have h := congrArg (fun μ : Measure OddCost => ∫⁻ x, F (markReturn n x) ∂μ)
    (firstReturn_increment_law s hs T n)
  rw [lintegral_map (f:=fun y : OddCost => F (markReturn n y))
    (hF.comp (markReturn_measurable n)) (shiftCost_measurable (-T))] at h
  exact h

def durationCost (x : MarkedReturn) : ℕ×ℝ := (x.1,x.2.2)
lemma durationCost_measurable : Measurable durationCost :=
  measurable_fst.prodMk (measurable_snd.comp measurable_snd)

def jointCycleLaw : Measure (ℕ×ℝ) := markedCycleLaw.map durationCost
instance : IsProbabilityMeasure jointCycleLaw :=
  (Measure.isProbabilityMeasure_map_iff (μ:=markedCycleLaw)
    durationCost_measurable.aemeasurable).mpr inferInstance

lemma joint_duration_projection : jointCycleLaw.map Prod.fst=durationLaw := by
  rw [jointCycleLaw,durationLaw,Measure.map_map measurable_fst durationCost_measurable]
  rfl

lemma joint_cost_projection : jointCycleLaw.map Prod.snd=cycleCostLaw := by
  rw [jointCycleLaw,Measure.map_map measurable_snd durationCost_measurable]
  exact markedCycleLaw_cost_projection

lemma joint_increment_integral (z : OddCost) (hz : z∈returnSet)
    {F : ℕ×ℝ→ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, F (y.1,y.2.2-z.2) ∂markedReturnLaw z) = ∫⁻ u, F u ∂jointCycleLaw := by
  have h := congrArg (fun μ : Measure MarkedReturn => ∫⁻ y, F (durationCost y) ∂μ)
    (marked_increment_law z.1 hz z.2)
  rw [lintegral_map (f:=fun y : MarkedReturn => F (durationCost y))
    (hF.comp durationCost_measurable) (markedShift_measurable (-z.2))] at h
  rw [jointCycleLaw,lintegral_map hF durationCost_measurable]
  simpa only [durationCost,markedShift,shiftCost,sub_eq_add_neg] using h

/-- Finite actual stopped-cycle expectations, retaining the joint increment
law rather than supplying iid variables as external premises. -/
def jointProductExpectation : List (ℕ×ℝ→ℝ≥0∞) → OddCost → ℝ≥0∞
  | [], _ => 1
  | F::Fs,z => ∫⁻ y, F (y.1,y.2.2-z.2) * jointProductExpectation Fs y.2 ∂markedReturnLaw z

theorem finite_joint_cycle_factorization (Fs : List (ℕ×ℝ→ℝ≥0∞))
    (hFs : ∀ F∈Fs,Measurable F) (z : OddCost) (hz : z∈returnSet) :
    jointProductExpectation Fs z = (Fs.map (fun F => ∫⁻ u,F u ∂jointCycleLaw)).prod := by
  induction Fs generalizing z with
  | nil => rfl
  | cons F Fs ih =>
    have hF : Measurable F := hFs F (by simp)
    have hrest : ∀ G∈Fs,Measurable G := fun G hG => hFs G (by simp [hG])
    change (∫⁻ y,F (y.1,y.2.2-z.2)*jointProductExpectation Fs y.2 ∂markedReturnLaw z)=
      (∫⁻ u,F u ∂jointCycleLaw)*(Fs.map (fun F => ∫⁻ u,F u ∂jointCycleLaw)).prod
    calc
      _ = ∫⁻ y,F (y.1,y.2.2-z.2)*(Fs.map (fun F => ∫⁻ u,F u ∂jointCycleLaw)).prod ∂markedReturnLaw z := by
        apply lintegral_congr_ae
        filter_upwards [markedReturnLaw_ae_regeneration z] with y hy
        rw [ih hrest y.2 hy]
      _ = (∫⁻ y,F (y.1,y.2.2-z.2) ∂markedReturnLaw z)*(Fs.map (fun F => ∫⁻ u,F u ∂jointCycleLaw)).prod :=
        lintegral_mul_const _ (hF.comp (measurable_fst.prodMk
          ((measurable_snd.comp measurable_snd).sub measurable_const)))
      _ = _ := by rw [joint_increment_integral z hz hF]

/-- Actual first return and survival masses at the regenerative root. -/
def root : OddCost := (regenerationState,0)
def ret (n : ℕ) : ℝ≥0∞ := firstReturn n root univ
def survive (n : ℕ) : ℝ≥0∞ := (costKilled^n) root univ

lemma ret_total : ∑' n,ret n=1 := by
  unfold ret
  rw [← Kernel.sum_apply' firstReturn root MeasurableSet.univ]
  change returnLaw root univ=1
  exact measure_univ

lemma survive_balance (n : ℕ) : survive n + ∑ j∈Finset.range n,ret j=1 :=
  return_finite_mass n root

lemma ret_tail (n : ℕ) : (∑' j,if n≤j then ret j else 0)=survive n := by
  let p := ∑ j∈Finset.range n,ret j
  let tail := ∑' j, if n≤j then ret j else 0
  have hp : (∑' j,if j<n then ret j else 0)=p := by
    rw [tsum_eq_sum (s:=Finset.range n)]
    · apply Finset.sum_congr rfl
      intro j hj
      simp [Finset.mem_range.mp hj]
    · intro j hj
      simp [show ¬j<n from fun h => hj (Finset.mem_range.mpr h)]
  have hs : p+tail=1 := by
    change p + (∑' j,if n≤j then ret j else 0)=1
    rw [←hp,←ENNReal.tsum_add,←ret_total]
    apply tsum_congr
    intro j
    by_cases hj : j<n
    · simp [hj,not_le.mpr hj]
    · simp [hj,le_of_not_gt hj]
  have hk := survive_balance n
  change survive n+p=1 at hk
  have he : p+tail=p+survive n := hs.trans (by simpa [add_comm] using hk.symm)
  have hpne : p≠∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [←hs]; exact le_add_of_nonneg_right zero_le)
  have htne : tail≠∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [←hs]; exact le_add_of_nonneg_left zero_le)
  have hkne : survive n≠∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [←hk]; exact le_add_of_nonneg_right zero_le)
  have hr := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add hpne htne,ENNReal.toReal_add hpne hkne] at hr
  have hre : tail.toReal=(survive n).toReal := by linarith
  have hrr := congrArg ENNReal.ofReal hre
  simpa [ENNReal.ofReal_toReal htne,ENNReal.ofReal_toReal hkne,tail] using hrr

/-- Exact number-of-visits identity, not merely duration integrability. -/
lemma duration_lintegral_eq_occupation :
    (∫⁻ n : ℕ,(n:ℝ≥0∞) ∂durationLaw)=occupationMeasure univ := by
  rw [durationLaw_lintegral]
  change (∑' n, ((2*(n+1):ℕ):ℝ≥0∞)*ret n)=_
  calc
    _ = ∑' n : ℕ,∑' j : ℕ,if j≤n then 2*ret n else 0 := by
      apply tsum_congr
      intro n
      rw [tsum_eq_sum (s:=Finset.range (n+1))]
      · have he : (∑ j∈Finset.range (n+1),if j≤n then 2*ret n else 0)=
            ∑ _j∈Finset.range (n+1),2*ret n := by
          apply Finset.sum_congr rfl
          intro j hj
          simp [show j≤n by exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)]
        rw [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        push_cast
        rw [mul_comm (2:ℝ≥0∞) (↑n+1),mul_assoc]
      · intro j hj
        have hh : ¬j<n+1 := fun h => hj (Finset.mem_range.mpr h)
        simp [show ¬j≤n by omega]
    _ = ∑' j : ℕ,∑' n : ℕ,if j≤n then 2*ret n else 0 := ENNReal.tsum_comm
    _ = ∑' j,2*survive j := by
      apply tsum_congr
      intro j
      rw [←ret_tail j,←ENNReal.tsum_mul_left]
      apply tsum_congr
      intro n
      by_cases h : j≤n <;> simp [h]
    _ = _ := by
      rw [occupationMeasure,occupationKernel,Kernel.sum_apply' _ _ MeasurableSet.univ]
      apply tsum_congr
      intro n
      exact (visitBlock_mass n root).symm

lemma duration_mean_eq : (∫ n : ℕ,(n:ℝ) ∂durationLaw) =
    (stateMeasure univ).toReal / beta := by
  have hm : occupationMeasure univ < ∞ := measure_lt_top _ _
  have hi : Integrable (fun n : ℕ => (n:ℝ)) durationLaw := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable,?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun n : ℕ => (Nat.cast_nonneg n : (0:ℝ)≤n)))).mpr
    simp only [ENNReal.ofReal_natCast,duration_lintegral_eq_occupation]
    exact hm
  have he := duration_lintegral_eq_occupation
  simp only [←ENNReal.ofReal_natCast] at he
  rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun n : ℕ => (Nat.cast_nonneg n : (0:ℝ)≤n)))] at he
  have hmass := lintegral_state_occupation (Q:=fun _ => 1) measurable_const
  simp only [lintegral_const,one_mul] at hmass
  rw [hmass] at he
  have hr := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun n => Nat.cast_nonneg n)),
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal beta_pos.le] at hr
  simpa [div_eq_mul_inv,mul_comm] using hr

/-- Exact drift ratio relative to the genuine invariant mass. The separate
Dickman integral calculation identifies this mass as 1+4 exp(γ)^2. -/
theorem actual_mean_ratio :
    (∫ G : ℝ,G ∂cycleCostLaw) =
      (costMass/(stateMeasure univ).toReal)*(∫ n : ℕ,(n:ℝ) ∂durationLaw) := by
  have hMass : 0<(stateMeasure univ).toReal := ENNReal.toReal_pos
    (ne_of_gt Erdos970Dependency.RegenerationMass.stateMeasure_mass_pos) (measure_ne_top _ _)
  rw [Erdos970Dependency.CycleMeanCost.cycle_mean_eq,duration_mean_eq]
  field_simp [hMass.ne',beta_pos.ne']

end
end DotJac20261227.Eq1905Cycles




