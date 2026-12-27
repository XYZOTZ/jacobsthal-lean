import DotJac20261227.Eq1916Delay
import DotJac20261227.Eq1905Cycles

/-! Actual unfinished and initial excursion exponential moments. -/
namespace DotJac20261227.Eq1905Partial
open Filter Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal
open OAI.Erdos970
open NumberTheoryLean.PairedCostProcess NumberTheoryLean.CostReturnLaw
open NumberTheoryLean.CycleDurationMoments NumberTheoryLean.CycleCostMoments
open NumberTheoryLean.MarkedCycleLaw
noncomputable section
def ret (z : OddCost) (n : ℕ) : ℝ≥0∞ := firstReturn n z univ
def survive (z : OddCost) (n : ℕ) : ℝ≥0∞ := (costKilled ^ n) z univ

lemma ret_total (z : OddCost) : ∑' n,ret z n=1 := by
  unfold ret
  rw [← Kernel.sum_apply' firstReturn z MeasurableSet.univ]
  change returnLaw z univ=1
  exact measure_univ

lemma survive_balance (z : OddCost) (n : ℕ) : survive z n + ∑ j∈Finset.range n,ret z j=1 :=
  return_finite_mass n z


lemma ret_tail (z : OddCost) (n : ℕ) : (∑' j,if n≤j then ret z j else 0)=survive z n := by
  let p := ∑ j∈Finset.range n,ret z j
  let tail := ∑' j, if n≤j then ret z j else 0
  have hp : (∑' j,if j<n then ret z j else 0)=p := by
    rw [tsum_eq_sum (s:=Finset.range n)]
    · apply Finset.sum_congr rfl
      intro j hj
      simp [Finset.mem_range.mp hj]
    · intro j hj
      simp [show ¬j<n from fun h => hj (Finset.mem_range.mpr h)]
  have hs : p+tail=1 := by
    change p + (∑' j,if n≤j then ret z j else 0)=1
    rw [←hp,←ENNReal.tsum_add,←ret_total z]
    apply tsum_congr
    intro j
    by_cases hj : j<n
    · simp [hj,not_le.mpr hj]
    · simp [hj,le_of_not_gt hj]
  have hk := survive_balance z n
  change survive z n+p=1 at hk
  have he : p+tail=p+survive z n := hs.trans (by simpa [add_comm] using hk.symm)
  have hpne : p≠∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [←hs]; exact le_add_of_nonneg_right zero_le)
  have htne : tail≠∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [←hs]; exact le_add_of_nonneg_left zero_le)
  have hkne : survive z n≠∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [←hk]; exact le_add_of_nonneg_right zero_le)
  have hr := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add hpne htne,ENNReal.toReal_add hpne hkne] at hr
  have hre : tail.toReal=(survive z n).toReal := by linarith
  have hrr := congrArg ENNReal.ofReal hre
  simpa [ENNReal.ofReal_toReal htne,ENNReal.ofReal_toReal hkne,tail] using hrr


def moment (u : ℝ) (z : OddCost) : ℝ≥0∞ :=
  ∫⁻ n, ENNReal.ofReal (Real.exp (u*(n:ℝ))) ∂durationFrom z

lemma survival_weight_le (u : ℝ) (hu : 0≤u) (n : ℕ) (z : OddCost) :
    ENNReal.ofReal (Real.exp (u*(2*(n:ℝ)))) * survive z n ≤ moment u z := by
  rw [←ret_tail z n,←ENNReal.tsum_mul_left,moment,durationFrom_lintegral]
  apply ENNReal.tsum_le_tsum
  intro j
  by_cases h : n≤j
  · simp only [h, ↓reduceIte]
    apply mul_le_mul_of_nonneg_right _ zero_le
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hu
    push_cast
    have hj : (n:ℝ) ≤ (j:ℝ) := by exact_mod_cast h
    linarith
  · simp [h]

def weight (κ θ : ℝ) (n : ℕ) (z y : OddCost) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (θ*(y.2-z.2-κ*(2*(n:ℝ)))))

lemma weight_measurable (κ θ : ℝ) (n : ℕ) (z : OddCost) : Measurable (weight κ θ n z) := by
  unfold weight; fun_prop

theorem killed_partial_moment (κ θ u : ℝ) (hk : 0≤κ) (ht : 0≤θ)
    (hu : 0≤u) (htu : θ*Real.log 3 ≤ u) (n : ℕ) (z : OddCost) :
    (∫⁻ y, weight κ θ n z y ∂(costKilled^n) z) ≤ moment u z := by
  apply le_trans _ (survival_weight_le u hu n z)
  calc
    _ ≤ ∫⁻ _y, ENNReal.ofReal (Real.exp (u*(2*(n:ℝ)))) ∂(costKilled^n) z := by
      apply lintegral_mono_ae
      filter_upwards [costKilled_pow_cost_upper n z] with y hy
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hN : 0≤2*(n:ℝ) := by positivity
      calc
        _ ≤ θ*(2*(n:ℝ)*Real.log 3) := by
          apply mul_le_mul_of_nonneg_left _ ht
          linarith [mul_nonneg hk hN]
        _ = (θ*Real.log 3)*(2*(n:ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right htu hN
    _ = _ := by simp [survive]

theorem marked_moment_le (κ θ u : ℝ) (hk : 0≤κ) (ht : 0≤θ)
    (htu : θ*Real.log 3 ≤ u) (z : OddCost) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (θ*(x.2.2-z.2-κ*(x.1:ℝ)))) ∂markedReturnLaw z) ≤ moment u z := by
  rw [moment,durationFrom,lintegral_map (measurable_of_countable _) measurable_fst]
  apply lintegral_mono_ae
  filter_upwards [markedReturn_cost_upper z] with x hx
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hN : 0≤(x.1:ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ θ*((x.1:ℝ)*Real.log 3) := by
      apply mul_le_mul_of_nonneg_left _ ht
      linarith [mul_nonneg hk hN]
    _ = (θ*Real.log 3)*(x.1:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right htu hN

end
end DotJac20261227.Eq1905Partial
