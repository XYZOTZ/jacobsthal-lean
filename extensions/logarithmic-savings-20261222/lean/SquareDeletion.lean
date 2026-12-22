import SquareLengths
import JacobsthalResearch.Critical
import JacobsthalResearch.Semantics
open Filter Real OAI.Erdos970.NumberTheoryLean
open LargePrimeDeletion ProgressionSieve JacobsthalProgressionLength
namespace JacobsthalQueue
open JacobsthalResearch
noncomputable section
/-- The baseline's unconditional large-prime deletion constant also
applies at the new stretched-exponential length: its argument needs
only the interval envelope 2 z sqrt(z) ≤ Y ≤ z²/4. -/
theorem full_square_deletion {d : ℝ} (hd : 0<d) :
    ∀ᶠ z : ℝ in atTop,
      progressionLength (squareLength d z) ⌊z⌋₊ ≤ ⌊z⌋₊ ∧
      deletionBudget (squareLength d z) ⌊z⌋₊ ≤
        1275*(squareLength d z:ℝ)/(z*log z) := by
  filter_upwards [square_length_bounds hd, eventually_ge_atTop (4 : ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1] with z hy hz hl
  let Y := squareLength d z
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
        _ ≤ z ^ 2 / 4 := hy.2.2.2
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


def SquareSurplus (d b : ℝ) : Prop := ∀ᶠ z : ℝ in atTop, ∀ a : ℕ → ℕ,
    b*(squareLength d z : ℝ)*(log (log z))^2/(log z)^2 ≤
      ((cutoffSurvivors (squareLength d z) ⌊z⌋₊ a).card:ℝ)

/-- The only research premise here is the lower bound for small-prime
survivors. All single-prime and total large-prime deletion is discharged. -/
theorem square_of_surplus {c d b : ℝ} (hc : 0<c) (hcd : c<d) (hb : 0<b)
    (input : SquareSurplus d b) :
    ∀ᶠ k : ℕ in atTop,(JacobsthalResearch.h k : ℝ) ≤ squareScale c k := by
  have hd := hc.trans hcd
  have ht : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [cutoff_grows.eventually input,cutoff_grows.eventually (full_square_deletion hd),
    cutoff_grows.eventually (square_length_bounds hd),cutoff_grows.eventually_gt_atTop 1,
    cutoff_absorption hc hcd,JacobsthalQueue.deletion_separation 1275 hb,
    ht.eventually_ge_atTop 0,(tendsto_log_atTop.comp ht).eventually_ge_atTop 1]
    with k hsmall hdel hbounds hz hscale sep hk hlog
  let z := cutoff k
  let Y := squareLength d z
  have hz0 : 0<z := zero_lt_one.trans hz
  have hlen : 0<(Y:ℝ) := lt_of_lt_of_le (by positivity : 0<2*z*√z) hbounds.1
  have hJB : Targets.IsJacobsthalBound k Y := by
    apply isJacobsthalBound_of_cutoff_lower _ _ k hdel.1 hsmall
    exact (mul_le_mul_of_nonneg_left hdel.2 (Nat.cast_nonneg k)).trans_lt (sep Y hlen)
  have hcut : (k:ℝ) ≤ z := le_mul_of_one_le_right hk hlog
  exact (Nat.cast_le.mpr ((bound_iff_h_le k Y).mp hJB)).trans (hscale z hcut le_rfl)
end
end JacobsthalQueue
