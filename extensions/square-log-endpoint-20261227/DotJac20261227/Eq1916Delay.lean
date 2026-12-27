import OAI.NumberTheory.Jacobsthal.Renewal.SourceCycleDuration
import OAI.NumberTheory.Jacobsthal.Probability.MarkedReturnKernel

/-! Actual compact-uniform duration moments and exact missed-cycle mass for
§172.4. The duration is attached before the marked return law is summed, and
for even roots the actual first odd draw is included. -/
namespace DotJac20261227.Eq1916Delay
open Filter Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal BigOperators
open OAI.Erdos970
open NumberTheoryLean.TransitionKernels NumberTheoryLean.PairedCostProcess
open NumberTheoryLean.CostReturnLaw NumberTheoryLean.MarkedCycleLaw
open NumberTheoryLean.CycleDurationMoments NumberTheoryLean.PairedDrift
open NumberTheoryLean.InitialOddDraw NumberTheoryLean.InitialRegeneration
open Erdos970Dependency.MarkedVisits
noncomputable section

/-- Strengthen the existing pointwise finiteness to a genuine uniform growth
bound, using the actual pinned geometric first-return estimate and V=exp(s). -/
theorem return_duration_growth : ∃ θ C D : ℝ, 0<θ ∧ 0≤C ∧ 0<D ∧
    ∀ z : OddCost, (∫⁻ n, ENNReal.ofReal (Real.exp (θ*(n:ℝ))) ∂durationFrom z) ≤
      ENNReal.ofReal (C*(V z.1+D)) := by
  obtain ⟨m,hm,ρ,D,hρ,hρ1,hD,hb⟩ := firstReturn_geometric
  let θ := -Real.log ρ/(4*(m:ℝ))
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hθ : 0<θ := div_pos (neg_pos.mpr (Real.log_neg hρ hρ1)) (by positivity)
  have hrel : 4*(m:ℝ)*θ = -Real.log ρ := by dsimp [θ]; field_simp
  let A := Real.exp (-Real.log ρ+2*θ)
  let r := Real.exp (-2*θ)
  have hr0 : 0≤r := (Real.exp_pos _).le
  have hr1 : r<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum : Summable (fun n : ℕ => A*r^n) := (summable_geometric_of_lt_one hr0 hr1).mul_left A
  let c : ℝ≥0∞ := ∑' n : ℕ,ENNReal.ofReal (A*r^n)
  have hc : c≠∞ := hsum.tsum_ofReal_lt_top.ne
  let C := c.toReal
  have hC : 0≤C := ENNReal.toReal_nonneg
  have hCast : ENNReal.ofReal C=c := ENNReal.ofReal_toReal hc
  refine ⟨θ,C,D,hθ,hC,hD,?_⟩
  intro z
  have hW : 0<V z.1+D := add_pos (V_pos z.1) hD
  rw [durationFrom_lintegral]
  calc
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (A*r^n*(V z.1+D)) := by
      apply ENNReal.tsum_le_tsum
      intro n
      have hn := weighted_geometric_bound hm hρ hθ hrel n
      simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
      calc
        _ ≤ ENNReal.ofReal (Real.exp (θ*(2*((n:ℝ)+1))))*
            ENNReal.ofReal (ρ^(n/m)*(V z.1+D)) := mul_le_mul le_rfl (hb n z) zero_le zero_le
        _ = ENNReal.ofReal (Real.exp (θ*(2*((n:ℝ)+1)))*ρ^(n/m)*(V z.1+D)) := by
          rw [←ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1
          ring
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          dsimp [A,r]
          nlinarith [mul_le_mul_of_nonneg_right hn hW.le])
    _ = c*ENNReal.ofReal (V z.1+D) := by
      unfold c
      rw [←ENNReal.tsum_mul_right]
      apply tsum_congr
      intro n
      rw [←ENNReal.ofReal_mul (show 0≤A*r^n by dsimp [A,r]; positivity)]
    _ = _ := by rw [←hCast,←ENNReal.ofReal_mul hC]
/-- Uniform moment on the actual positive return-duration law for every bounded
odd start (not merely the regenerative starts). -/
theorem compact_odd_return_duration (S : ℝ) : ∃ θ B : ℝ,0<θ ∧ 0≤B ∧
    ∀ z : OddCost,z.1.1≤S →
      (∫⁻ n,ENNReal.ofReal (Real.exp (θ*(n:ℝ))) ∂durationFrom z) ≤ ENNReal.ofReal B := by
  obtain ⟨θ,C,D,hθ,hC,hD,h⟩ := return_duration_growth
  refine ⟨θ,C*(Real.exp S+D),hθ,by positivity,?_⟩
  intro z hz
  refine (h z).trans (ENNReal.ofReal_le_ofReal ?_)
  unfold V
  exact mul_le_mul_of_nonneg_left (add_le_add (Real.exp_le_exp.mpr hz) (le_refl D)) hC

/-- The true duration to the first odd regeneration, allowing zero steps if
already at a regenerative odd state. Includes the actual terminal state. -/
lemma durationHit_growth {θ C D : ℝ} (_hθ : 0<θ) (hC : 0≤C) (hD : 0<D)
    (h : ∀ z : OddCost, (∫⁻ n,ENNReal.ofReal (Real.exp (θ*(n:ℝ))) ∂durationFrom z) ≤
      ENNReal.ofReal (C*(V z.1+D))) (z : OddCost) :
    (∫⁻ x : MarkedReturn,ENNReal.ofReal (Real.exp (θ*(x.1:ℝ))) ∂durationHitOrReturn z) ≤
      ENNReal.ofReal ((C+1)*(V z.1+(D+1))) := by
  classical
  rw [durationHitOrReturn,Kernel.piecewise_apply]
  split_ifs
  · rw [Kernel.deterministic_apply,lintegral_dirac']
    · simp only [Nat.cast_zero,mul_zero,Real.exp_zero,ENNReal.ofReal_one]
      rw [←ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [V_one_le z.1])
    · exact (measurable_of_countable (fun n : ℕ => ENNReal.ofReal (Real.exp (θ*(n:ℝ))))).comp measurable_fst
  · rw [←lintegral_map (g:=Prod.fst)
        (measurable_of_countable (fun n : ℕ => ENNReal.ofReal (Real.exp (θ*(n:ℝ))))) measurable_fst]
    change (∫⁻ n,ENNReal.ofReal (Real.exp (θ*(n:ℝ))) ∂durationFrom z) ≤ _
    refine (h z).trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [V_one_le z.1]

def addFirstOdd (x : MarkedReturn) : MarkedReturn := (1+x.1,x.2)
lemma addFirstOdd_measurable : Measurable addFirstOdd :=
  (measurable_const.add measurable_fst).prodMk measurable_snd

/-- Actual initial delayed regeneration from an even state, with the first
odd draw and every paired-return step marked by its exact duration. -/
def delayedDuration : Kernel EvenState MarkedReturn :=
  (durationHitOrReturn ∘ₖ firstOdd).map addFirstOdd

instance : IsMarkovKernel delayedDuration := by
  unfold delayedDuration
  exact Kernel.IsMarkovKernel.map _ addFirstOdd_measurable

lemma delayedDuration_forget (s : EvenState) : (delayedDuration s).map Prod.snd=delayedRegeneration s := by
  rw [delayedDuration,Kernel.map_apply _ addFirstOdd_measurable,
    Measure.map_map measurable_snd addFirstOdd_measurable]
  have he : Prod.snd ∘ addFirstOdd = (Prod.snd : MarkedReturn→OddCost) := rfl
  rw [he,←Kernel.map_apply _ measurable_snd,Kernel.map_comp]
  have hK : durationHitOrReturn.map Prod.snd=hitOrReturn := by
    ext z : 1
    rw [Kernel.map_apply _ measurable_snd,durationHitOrReturn_forget]
  rw [hK,delayedRegeneration]

lemma delayedDuration_ae_regeneration (s : EvenState) :
    ∀ᵐ x ∂delayedDuration s,x.2∈returnSet := by
  apply (ae_map_iff measurable_snd.aemeasurable returnSet_measurable).mp
  rw [delayedDuration_forget]
  exact delayedRegeneration_ae_regeneration s

/-- Compact-uniform first-entrance duration moment for the actual even-root
path law. The odd draw may be unbounded; we use the genuine pinned first-draw
V-moment, not a hidden compact support assumption. -/
theorem compact_even_delay_duration (S : ℝ) : ∃ θ B : ℝ,0<θ ∧ 0≤B ∧
    ∀ s : EvenState,s.1≤S →
      (∫⁻ x : MarkedReturn,ENNReal.ofReal (Real.exp (θ*(x.1:ℝ))) ∂delayedDuration s) ≤ ENNReal.ofReal B := by
  obtain ⟨θ,C,D,hθ,hC,hD,h⟩ := return_duration_growth
  obtain ⟨B,hB,hfirst⟩ := firstOdd_weighted_exponential S 0 (D+1) (by norm_num) (by positivity)
  refine ⟨θ,Real.exp θ*(C+1)*B,hθ,by positivity,?_⟩
  intro s hs
  let F : MarkedReturn→ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (θ*(x.1:ℝ)))
  have hF : Measurable F := (measurable_of_countable (fun n : ℕ => ENNReal.ofReal (Real.exp (θ*(n:ℝ))))).comp measurable_fst
  change (∫⁻ x,F x ∂delayedDuration s) ≤ _
  rw [delayedDuration,Kernel.map_apply _ addFirstOdd_measurable,lintegral_map hF addFirstOdd_measurable,
    Kernel.lintegral_comp _ _ _ (g:=fun x : MarkedReturn => F (addFirstOdd x))
      (hF.comp addFirstOdd_measurable)]
  have hpoint (z : OddCost) : (∫⁻ x,F (addFirstOdd x) ∂durationHitOrReturn z) ≤
      ENNReal.ofReal (Real.exp θ*(C+1))*ENNReal.ofReal (V z.1+(D+1)) := by
    have he (x : MarkedReturn) : F (addFirstOdd x) = ENNReal.ofReal (Real.exp θ)*F x := by
      unfold F addFirstOdd
      rw [←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add]
      congr 2
      push_cast
      ring
    simp_rw [he]
    rw [lintegral_const_mul _ hF]
    have hb := durationHit_growth hθ hC hD h z
    calc
      _ ≤ ENNReal.ofReal (Real.exp θ)*ENNReal.ofReal ((C+1)*(V z.1+(D+1))) :=
        mul_le_mul le_rfl hb zero_le zero_le
      _ = _ := by
        rw [ENNReal.ofReal_mul (show 0≤C+1 by positivity),
          ENNReal.ofReal_mul (Real.exp_pos θ).le]
        ac_rfl
  calc
    _ ≤ ∫⁻ z,ENNReal.ofReal (Real.exp θ*(C+1))*ENNReal.ofReal (V z.1+(D+1)) ∂firstOdd s := lintegral_mono hpoint
    _ = ENNReal.ofReal (Real.exp θ*(C+1))*(∫⁻ z,ENNReal.ofReal (V z.1+(D+1)) ∂firstOdd s) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp θ*(C+1))*ENNReal.ofReal B := by
      apply mul_le_mul le_rfl _ zero_le zero_le
      simpa using hfirst s hs
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

/-- Actual probability of missing the prescribed even ratio window on every
one of k regenerative cycles. Existing branch restriction is exactly the
source mark [2.09,2.13], not a proposed independent Bernoulli variable. -/
theorem all_miss_mass (k : ℕ) (z : OddCost) (hz : z∈returnSet) :
    ((cycleBranchKernel false)^k) z univ=(1-markProbability)^k := by
  induction k generalizing z with
  | zero =>
    simp only [pow_zero]
    change (Kernel.id : Kernel OddCost OddCost) z univ=1
    rw [Kernel.id_apply]
    simp
  | succ k ih =>
    have hp : (cycleBranchKernel false)^(k+1) =
        ((cycleBranchKernel false)^k) ∘ₖ cycleBranchKernel false :=
      pow_succ (cycleBranchKernel false) k
    rw [hp,Kernel.comp_apply' _ _ _ MeasurableSet.univ]
    calc
      _ = ∫⁻ y,(1-markProbability)^k ∂cycleBranchKernel false z := by
        apply lintegral_congr_ae
        filter_upwards [cycleBranch_ae_regeneration false z] with y hy
        exact ih y hy
      _ = _ := by
        rw [lintegral_const,cycleBranch_mass false z hz,branchCostLaw_false,unmarkedCostLaw_mass,pow_succ]

end
end DotJac20261227.Eq1916Delay



