import DotJac20261227.Eq1905Renewal
import DotJac20261227.Eq1905Partial
import DotJac20261227.Eq1905Completed

/-! Finite-horizon concentration from the actual (untruncated) marked first
return, including the partial last excursion. All indices here count pairs. -/
namespace DotJac20261227.Eq1905FiniteHorizon
open Filter Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal
open OAI.Erdos970 NumberTheoryLean.PairedCostProcess NumberTheoryLean.CostReturnLaw
open NumberTheoryLean.CycleDurationMoments NumberTheoryLean.MarkedCycleLaw
open DotJac20261227.Eq1905Partial DotJac20261227.Eq1905Renewal
noncomputable section

def W (κ θ : ℝ) (n : ℕ) (z : OddCost) : ℝ≥0∞ :=
  ∫⁻ y, weight κ θ n z y ∂(pairedCostKernel^n) z
def A (κ θ : ℝ) (j : ℕ) (z : OddCost) : ℝ≥0∞ :=
  ∫⁻ y, weight κ θ (j+1) z y ∂firstReturn j z

lemma weight_add (κ θ : ℝ) (j k : ℕ) (z y t : OddCost) :
    weight κ θ (j+k) z t = weight κ θ j z y * weight κ θ k y t := by
  unfold weight
  rw [←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add]
  congr 2; push_cast; ring

theorem all_return_weights (κ θ : ℝ) (z : OddCost) :
    (∑' j,A κ θ j z) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (θ*(x.2.2-z.2-κ*(x.1:ℝ)))) ∂markedReturnLaw z := by
  rw [markedReturnLaw,Kernel.sum_apply,lintegral_sum_measure]
  apply tsum_congr
  intro j
  rw [firstMarkedReturn,Kernel.map_apply _ (markReturn_measurable j),
    lintegral_map (f:=fun x : MarkedReturn => ENNReal.ofReal (Real.exp (θ*(x.2.2-z.2-κ*(x.1:ℝ)))))
      (by fun_prop) (markReturn_measurable j)]
  unfold A
  apply lintegral_congr
  intro y
  simp [weight,markReturn]

lemma kernel_sum_lintegral (f : ℕ → Kernel OddCost OddCost) (n : ℕ) (z : OddCost) (g : OddCost → ℝ≥0∞) :
    (∫⁻ y,g y ∂(∑ j ∈ Finset.range n,f j) z) = ∑ j ∈ Finset.range n,∫⁻ y,g y ∂f j z := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,Finset.sum_range_succ,add_apply,lintegral_add_measure,ih]

theorem finite_residual (κ θ : ℝ) (n : ℕ) (z : OddCost) (U : ℝ≥0∞)
    (hf : ∀ k<n, ∀ y∈returnSet, W κ θ k y ≤ U) :
    W κ θ n z ≤ (∫⁻ y,weight κ θ n z y ∂(costKilled^n) z) + (∑' j,A κ θ j z)*U := by
  rw [W,paired_power_renewal,add_apply,lintegral_add_measure,kernel_sum_lintegral]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ j ∈ Finset.range n,A κ θ j z * U := by
      apply Finset.sum_le_sum
      intro j hj
      let k := n-(j+1)
      have hjn := Finset.mem_range.mp hj
      have hsum : n=(j+1)+k := by dsimp [k]; omega
      have hkn : k<n := by dsimp [k]; omega
      rw [Kernel.lintegral_comp _ _ _ (weight_measurable κ θ n z)]
      rw [A,←lintegral_mul_const U (weight_measurable κ θ (j+1) z)]
      apply lintegral_mono_ae
      have hret : ∀ᵐ y ∂firstReturn j z, y∈returnSet :=
        (ae_iff.mpr (firstReturn_off_returnSet j z))
      filter_upwards [hret] with y hy
      change (∫⁻ t, weight κ θ n z t ∂(pairedCostKernel^k) y) ≤ weight κ θ (j+1) z y * U
      simp_rw [show ∀ t, weight κ θ n z t = weight κ θ (j+1) z y * weight κ θ k y t from
        fun t => (congrArg (fun a => weight κ θ a z t) hsum).trans (weight_add κ θ (j+1) k z y t)]
      have hm : weight κ θ (j+1) z y ≠ ∞ := ENNReal.ofReal_ne_top
      rw [lintegral_const_mul' _ _ hm]
      exact mul_le_mul_of_nonneg_left (hf k hkn y hy) zero_le
    _ ≤ _ := by
      rw [←ENNReal.tsum_mul_right]
      exact ENNReal.sum_le_tsum _

/-- A common B bounding partial excursions on the regeneration set suffices;
the probability estimates absorb the harmless factor n+1 in the prefactor. -/
theorem regenerative_moment (κ θ : ℝ) (B : ℝ≥0∞)
    (hB : ∀ n, ∀ z∈returnSet, (∫⁻ y,weight κ θ n z y ∂(costKilled^n) z) ≤ B)
    (hA : ∀ z∈returnSet, (∑' j,A κ θ j z) ≤ 1) (n : ℕ) :
    ∀ z∈returnSet, W κ θ n z ≤ (n+1:ℕ)*B := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hz
    apply (finite_residual κ θ n z ((n:ℝ≥0∞)*B) ?_).trans
    · calc
        _ ≤ B+1*((n:ℝ≥0∞)*B) := add_le_add (hB n z hz) (mul_le_mul_of_nonneg_right (hA z hz) zero_le)
        _ = _ := by push_cast; ring
    · intro k hk y hy
      apply (ih k hk y hy).trans
      apply mul_le_mul_of_nonneg_right _ zero_le
      exact_mod_cast (show k+1≤n by omega)
/-- Concrete compact-to-growing odd-state estimate on the actual paired process.
The only growth with the terminal horizon is the scalar factor 1+nB. -/
theorem actual_odd_moment (κ : ℝ) (hk : 0 < κ) (hκ : Eq1905CycleTilt.drift < κ) :
    ∃ θ C D : ℝ, ∃ B : ℝ≥0∞, 0 < θ ∧ 0 ≤ C ∧ 0 < D ∧ B ≠ ∞ ∧
      ∀ n z, W κ θ n z ≤
        ENNReal.ofReal (C*(NumberTheoryLean.PairedDrift.V z.1+D)) * (1+(n:ℝ≥0∞)*B) := by
  obtain ⟨u,C,D,hu,hC,hD,hM⟩ := Eq1916Delay.return_duration_growth
  have hl : 0<Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨θ,hθ,hcap,hi,hmg⟩ := Eq1905CycleTilt.negative_drift_tilt κ (u/Real.log 3) hk hκ (div_pos hu hl)
  have hθu : θ*Real.log 3 ≤ u := (lt_div_iff₀ hl).mp hcap |>.le
  let B := ENNReal.ofReal (C*(Real.exp 3+D))
  have hB : ∀ n, ∀ z∈returnSet, (∫⁻ y,weight κ θ n z y ∂(costKilled^n) z) ≤ B := by
    intro n z hz
    apply (killed_partial_moment κ θ u hk.le hθ.le hu.le hθu n z).trans
    apply (hM z).trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_left _ hC
    apply add_le_add _ le_rfl
    exact Real.exp_le_exp.mpr (show z.1.1≤3 from hz)
  have hA : ∀ z∈returnSet, (∑' j,A κ θ j z) ≤ 1 := by
    intro z hz
    rw [all_return_weights]
    change (∫⁻ y,Eq1905Completed.tilt κ θ (y.1,y.2.2-z.2) ∂markedReturnLaw z) ≤ 1
    rw [Eq1905Completed.actual_tilt_lintegral κ θ hi z hz,←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hmg.le
  refine ⟨θ,C,D,B,hθ,hC,hD,ENNReal.ofReal_ne_top,?_⟩
  intro n z
  have hres := finite_residual κ θ n z ((n:ℝ≥0∞)*B) (by
    intro k hk' y hy
    apply (regenerative_moment κ θ B hB hA k y hy).trans
    apply mul_le_mul_of_nonneg_right _ zero_le
    exact_mod_cast (show k+1≤n by omega))
  have hpart := (killed_partial_moment κ θ u hk.le hθ.le hu.le hθu n z).trans (hM z)
  have hall : (∑' j,A κ θ j z) ≤ ENNReal.ofReal (C*(NumberTheoryLean.PairedDrift.V z.1+D)) := by
    rw [all_return_weights]
    exact (marked_moment_le κ θ u hk.le hθ.le hθu z).trans (hM z)
  exact hres.trans (by rw [mul_add,mul_one]; exact add_le_add hpart (mul_le_mul_of_nonneg_right hall zero_le))

end
end DotJac20261227.Eq1905FiniteHorizon
