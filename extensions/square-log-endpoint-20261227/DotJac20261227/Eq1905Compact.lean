import DotJac20261227.Eq1905FiniteHorizon
import DotJac20261227.Eq1905Parity
import OAI.NumberTheory.Jacobsthal.Estimates.InitialOddDraw
namespace DotJac20261227.Eq1905Compact
open Filter Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal
open OAI.Erdos970 NumberTheoryLean.TransitionKernels NumberTheoryLean.PairedCostProcess
open NumberTheoryLean.PairedCostGrouping NumberTheoryLean.FinitePathGeometry NumberTheoryLean.FinitePathMeasures
open NumberTheoryLean.PairedDrift NumberTheoryLean.InitialOddDraw NumberTheoryLean.CycleCostMoments
open Eq1905Partial Eq1905FiniteHorizon Eq1905Parity
noncomputable section

theorem raw_even_odd_start (κ θ : ℝ) (n : ℕ) (z : OddCost) :
    rawW κ θ (2*n) (embedOdd z) = W κ θ n z := by
  rw [rawW,←raw_even_power,lintegral_map (raw_weight_measurable ..) embedOdd_measurable,W]
  apply lintegral_congr
  intro t
  simp [rawWeight,Eq1905Partial.weight,embedOdd]

theorem odd_all_horizons (κ θ : ℝ) (hk : 0≤κ) (ht : 0≤θ) (B : ℝ≥0∞)
    (F : OddCost → ℝ≥0∞)
    (hF : ∀ n z, W κ θ n z ≤ F z*(1+(n:ℝ≥0∞)*B)) (n : ℕ) (z : OddCost) :
    rawW κ θ n (embedOdd z) ≤
      ENNReal.ofReal (Real.exp (θ*Real.log 3)) * (F z*(1+(n:ℝ≥0∞)*B)) := by
  let q := n/2
  have hqn : q≤n := Nat.div_le_self _ _
  have hscale : F z*(1+(q:ℝ≥0∞)*B) ≤ F z*(1+(n:ℝ≥0∞)*B) := by
    gcongr
  have hQ : (1:ℝ≥0∞)≤ENNReal.ofReal (Real.exp (θ*Real.log 3)) := by
    rw [←ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg ht (Real.log_nonneg (by norm_num))))
  have hev : n=2*q ∨ n=2*q+1 := by dsimp [q]; omega
  rcases hev with he|ho
  · calc
      _ = W κ θ q z := by rw [he,raw_even_odd_start]
      _ ≤ F z*(1+(n:ℝ≥0∞)*B) := (hF q z).trans hscale
      _ ≤ _ := le_mul_of_one_le_left zero_le hQ
  · calc
      _ = rawW κ θ (2*q+1) (embedOdd z) := by rw [ho]
      _ ≤ _ := (raw_last_step κ θ hk ht (2*q) (embedOdd z)).trans (by
        rw [raw_even_odd_start]
        exact mul_le_mul_of_nonneg_left ((hF q z).trans hscale) zero_le)

lemma actual_even_first_draw_bound (S D : ℝ) (hD : 0≤D) :
    ∃ L : ℝ, 0≤L ∧ ∀ s : EvenState,s.1≤S →
      (∫⁻ t : OddState, ENNReal.ofReal (V t+D) ∂evenToOdd s) ≤ ENNReal.ofReal L := by
  obtain ⟨L,hL,h⟩ := firstOdd_weighted_exponential S 0 D (by norm_num) hD
  refine ⟨L,hL,?_⟩
  intro s hs
  have hb := h s hs
  simp only [zero_mul,Real.exp_zero,one_mul] at hb
  rw [firstOdd,Kernel.map_apply _ firstOddUpdate_measurable,
    lintegral_map (f:=fun z : OddCost => ENNReal.ofReal (V z.1+D))
      (ENNReal.measurable_ofReal.comp ((V_measurable.comp measurable_fst).add measurable_const))
      firstOddUpdate_measurable] at hb
  exact hb

theorem raw_first_even (κ θ T D : ℝ) (hk : 0≤κ) (ht : 0≤θ) (s : EvenState) (n : ℕ)
    (H : ℝ≥0∞)
    (hodd : ∀ t : OddState, ∀ T', rawW κ θ n (embedOdd (t,T')) ≤ H*ENNReal.ofReal (V t+D)) :
    rawW κ θ (n+1) (.inl s,T) ≤
      (ENNReal.ofReal (Real.exp (θ*Real.log 3))*H) *
        (∫⁻ t : OddState,ENNReal.ofReal (V t+D) ∂evenToOdd s) := by
  have hp : costKernel^(n+1)= (costKernel^n) ∘ₖ costKernel := pow_succ _ _
  have hf : Measurable (fun t : OddState => ENNReal.ofReal (V t+D)) :=
    ENNReal.measurable_ofReal.comp (V_measurable.add measurable_const)
  rw [rawW,hp,Kernel.lintegral_comp _ _ _ (raw_weight_measurable ..),
    costKernel_even_lintegral s T ((raw_weight_measurable κ θ (n+1) (.inl s,T)).lintegral_kernel),
    ←lintegral_const_mul _ hf]
  apply lintegral_mono
  intro t
  let z := embedOdd (t,T+cost t.1)
  calc
    _ ≤ ∫⁻ y,ENNReal.ofReal (Real.exp (θ*Real.log 3)) * rawWeight κ θ n z y ∂(costKernel^n) z := by
      apply lintegral_mono
      intro y
      change rawWeight κ θ (n+1) (.inl s,T) y ≤ ENNReal.ofReal (Real.exp (θ*Real.log 3)) * rawWeight κ θ n z y
      unfold rawWeight
      rw [←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      change θ*(y.2-T-κ*((n+1:ℕ):ℝ)) ≤ θ*Real.log 3 + θ*(y.2-(T+cost t.1)-κ*(n:ℝ))
      push_cast
      nlinarith [mul_nonneg ht hk, mul_le_mul_of_nonneg_left (draw_cost_le_log_three (by linarith [t.2] : (1/2:ℝ)≤t.1)) ht]
    _ = ENNReal.ofReal (Real.exp (θ*Real.log 3)) * rawW κ θ n z := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; rfl
    _ ≤ _ := by
      change ENNReal.ofReal (Real.exp (θ*Real.log 3)) * rawW κ θ n z ≤ (ENNReal.ofReal (Real.exp (θ*Real.log 3))*H) * ENNReal.ofReal (V t+D)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hodd t (T+cost t.1)) zero_le

/-- The actual raw-process compact MGF, uniform in parity and in the initial clock. -/
theorem actual_compact_mgf (S κ : ℝ) (hk : 0<κ) (hκ : Eq1905CycleTilt.drift<κ) :
    ∃ θ : ℝ, ∃ J B : ℝ≥0∞, 0<θ ∧ J≠∞ ∧ B≠∞ ∧
      ∀ n (z : CostState), stateRatio z.1 ≤ S →
        rawW κ θ n z ≤ J*(1+(n:ℝ≥0∞)*B) := by
  obtain ⟨θ,C,D,B,hθ,hC,hD,hB,hw⟩ := actual_odd_moment κ hk hκ
  let Q := ENNReal.ofReal (Real.exp (θ*Real.log 3))
  let H := ENNReal.ofReal C
  obtain ⟨L,hL,hfirst⟩ := actual_even_first_draw_bound S D hD.le
  let Jodd := Q*H*ENNReal.ofReal (Real.exp S+D)
  let Jeven := Q*(Q*H)*ENNReal.ofReal L
  let J := max 1 (max Jodd Jeven)
  have hJ : J≠∞ := by dsimp [J,Jodd,Jeven,Q,H]; finiteness
  refine ⟨θ,J,B,hθ,hJ,hB,?_⟩
  have ho (n : ℕ) (z : OddCost) :
      rawW κ θ n (embedOdd z) ≤ (Q*H*(1+(n:ℝ≥0∞)*B))*ENNReal.ofReal (V z.1+D) := by
    apply (odd_all_horizons κ θ hk.le hθ.le B _ hw n z).trans
    rw [ENNReal.ofReal_mul hC]
    exact le_of_eq (by dsimp [Q,H]; ac_rfl)
  intro n z hs
  obtain ⟨s,T⟩ := z
  cases s with
  | inr s =>
    have hs' : s.1≤S := hs
    have hf : ENNReal.ofReal (V s+D)≤ ENNReal.ofReal (Real.exp S+D) :=
      ENNReal.ofReal_le_ofReal (add_le_add (Real.exp_le_exp.mpr hs') le_rfl)
    apply (ho n (s,T)).trans
    calc
      _ ≤ (Q*H*(1+(n:ℝ≥0∞)*B))*ENNReal.ofReal (Real.exp S+D) :=
        mul_le_mul_of_nonneg_left hf zero_le
      _ = Jodd*(1+(n:ℝ≥0∞)*B) := by dsimp [Jodd]; ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) zero_le
  | inl s =>
    have hs' : s.1≤S := hs
    cases n with
    | zero =>
      change (∫⁻ y, rawWeight κ θ 0 (.inl s,T) y ∂Measure.dirac (.inl s,T)) ≤ _
      rw [lintegral_dirac' _ (raw_weight_measurable ..)]
      simp only [rawWeight,sub_self,Nat.cast_zero,mul_zero,Real.exp_zero,ENNReal.ofReal_one,zero_mul,add_zero,mul_one]
      exact le_max_left ..
    | succ n =>
      let Hn := Q*H*(1+(n:ℝ≥0∞)*B)
      have he := raw_first_even κ θ T D hk.le hθ.le s n Hn (fun t t' => ho n (t,t'))
      apply he.trans
      calc
        _ ≤ (Q*Hn)*ENNReal.ofReal L := mul_le_mul_of_nonneg_left (hfirst s hs') zero_le
        _ = Jeven*(1+(n:ℝ≥0∞)*B) := by dsimp [Jeven,Hn]; ac_rfl
        _ ≤ _ := by
          apply mul_le_mul _ _ zero_le zero_le
          · exact (le_max_right ..).trans (le_max_right ..)
          · gcongr; exact_mod_cast (Nat.le_succ n)

end
end DotJac20261227.Eq1905Compact
