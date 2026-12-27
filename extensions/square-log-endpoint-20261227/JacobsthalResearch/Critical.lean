import JacobsthalResearch.Target
import OAI.NumberTheory.Jacobsthal.Conclusions.JacobsthalProgressionLength

open Filter Real OAI.Erdos970.NumberTheoryLean
open LargePrimeDeletion ProgressionSieve JacobsthalProgressionLength

namespace JacobsthalResearch

noncomputable def criticalLength (C z : ℝ) : ℕ :=
  ⌊z ^ 2 / (log z) ^ C⌋₊

/-- 式 (1678) 中足以推出覆盖上界的部分。常数和门槛均先于余数选择。 -/
def CriticalLower (C : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ z : ℝ in atTop, ∀ a : ℕ → ℕ,
    c * (criticalLength C z : ℝ) * log (log z) / (log z) ^ 2 ≤
      ((cutoffSurvivors (criticalLength C z) ⌊z⌋₊ a).card : ℝ)

theorem critical_length_bounds {C : ℝ} (hC : 0 < C) :
    ∀ᶠ z : ℝ in atTop,
      2 * z * √z ≤ (criticalLength C z : ℝ) ∧
      (criticalLength C z : ℝ) ≤ z ^ 2 / (log z) ^ C ∧
      (criticalLength C z : ℝ) ≤ z ^ 2 / 4 := by
  have hs := (isLittleO_log_rpow_rpow_atTop C
    (show (0 : ℝ) < 1 / 2 by norm_num)).bound (show (0 : ℝ) < 1 / 4 by norm_num)
  filter_upwards [hs, eventually_ge_atTop (2 : ℝ),
    ((tendsto_rpow_atTop hC).comp tendsto_log_atTop).eventually_ge_atTop 4] with z h hz hlarge
  change 4 ≤ (log z) ^ C at hlarge
  have hz0 : 0 < z := by linarith
  have hd : 0 < (log z) ^ C := by linarith
  have hs1 : 1 ≤ √z := one_le_sqrt.mpr (by linarith)
  have hs0 : 0 < √z := by linarith
  have hsmall : (log z) ^ C ≤ 1 / 4 * √z := by
    simpa only [← sqrt_eq_rpow, Real.norm_eq_abs, abs_of_pos hs0, abs_of_pos hd] using h
  have hlow : 4 * z * √z ≤ z ^ 2 / (log z) ^ C := by
    calc
      _ = z ^ 2 / (1 / 4 * √z) := by
        apply (eq_div_iff (by positivity : (1:ℝ)/4 * √z ≠ 0)).mpr
        linear_combination z * Real.sq_sqrt hz0.le
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) hd hsmall
  have hf := Nat.lt_floor_add_one (z ^ 2 / (log z) ^ C)
  have hu := Nat.floor_le (show 0 ≤ z ^ 2 / (log z) ^ C by positivity)
  unfold criticalLength
  refine ⟨?_, hu, hu.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hlarge)⟩
  nlinarith [mul_le_mul_of_nonneg_left hs1 hz0.le]

/-- 上游的等差数列估计在临界长度下仍给出所需的对数因子。 -/
theorem critical_deletion {C : ℝ} (hC : 0 < C) :
    ∀ᶠ z : ℝ in atTop,
      progressionLength (criticalLength C z) ⌊z⌋₊ ≤ ⌊z⌋₊ ∧
      deletionBudget (criticalLength C z) ⌊z⌋₊ ≤
        1275 * (criticalLength C z : ℝ) / (z * log z) := by
  filter_upwards [critical_length_bounds hC, eventually_ge_atTop (4 : ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1] with z hy hz hl
  let Y := criticalLength C z
  let Z := ⌊z⌋₊
  let T : ℝ := progressionLength Y Z
  have hz0 : 0 < z := by linarith
  have hl0 : 0 < log z := by linarith
  have hs : 1 ≤ √z := one_le_sqrt.mpr (by linarith)
  have hy0 : z ≤ (Y : ℝ) := by
    exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left hs hz0.le] :
      z ≤ 2 * z * √z) hy.1
  have hT := progression_real_bounds Y Z
  have hz1 : z ≤ (Z : ℝ) + 1 := (Nat.lt_floor_add_one z).le
  have hzu : (Z : ℝ) + 1 ≤ 2 * z := by
    have : (Z : ℝ) ≤ z := Nat.floor_le hz0.le
    linarith
  have hTlo : √z ≤ T := by
    apply le_trans _ hT.1
    apply (le_div_iff₀ (by positivity : 0 < (Z : ℝ) + 1)).mpr
    exact (mul_le_mul_of_nonneg_left hzu (sqrt_nonneg z)).trans
      (by rw [mul_comm]; exact hy.1)
  have hThi : T ≤ (Y : ℝ) / z + 1 :=
    hT.2.trans (add_le_add (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hz0 hz1) le_rfl)
  have htlog : log z / 2 ≤ log T := by
    rw [← log_sqrt hz0.le]
    exact Real.log_le_log (Real.sqrt_pos.mpr hz0) hTlo
  refine ⟨Nat.le_floor ?_, ?_⟩
  · change T ≤ z
    have : (Y : ℝ) / z ≤ z / 4 := (div_le_iff₀ hz0).mpr (by
      calc
        _ ≤ z ^ 2 / 4 := hy.2.2
        _ = z / 4 * z := by ring)
    linarith
  have hT2 : T ≤ 2 * (Y : ℝ) / z := by
    have : 1 ≤ (Y : ℝ) / z := (one_le_div hz0).mpr hy0
    linarith [show 2 * (Y : ℝ) / z = 2 * ((Y : ℝ) / z) by ring]
  have hden : log z ≤ 2 * √z := by
    have := log_le_sub_one_of_pos (Real.sqrt_pos.mpr hz0)
    rw [log_sqrt hz0.le] at this
    linarith
  have hone : 1 ≤ (Y : ℝ) / (z * log z) := by
    apply (one_le_div (by positivity : 0 < z * log z)).mpr
    exact (mul_le_mul_of_nonneg_left hden hz0.le).trans
      (by rw [mul_left_comm, ← mul_assoc]; exact hy.1)
  have hq : T / log T ≤ 4 * ((Y : ℝ) / (z * log z)) := by
    calc
      _ ≤ (2 * (Y : ℝ) / z) / (log z / 2) :=
        (div_le_div_of_nonneg_right hT2 ((half_pos hl0).le.trans htlog)).trans
          (div_le_div_of_nonneg_left (by positivity) (half_pos hl0) htlog)
      _ = _ := by ring
  change 255 * (1 + T / log T) ≤ 1275 * (Y : ℝ) / (z * log z)
  rw [mul_div_assoc]
  linarith

end JacobsthalResearch
