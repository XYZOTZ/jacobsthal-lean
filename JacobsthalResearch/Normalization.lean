import JacobsthalResearch.Transfer
import OAI.NumberTheory.Jacobsthal.Sieve.ClosedEulerIndividualUpper

open Filter Real
open scoped Topology
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open LargePrimeDeletion

namespace JacobsthalResearch
noncomputable section

def normalizedCount (C z w : ℝ) (a : ℕ → ℕ) :=
  ((log z / log w)^2 / ((criticalLength C z : ℝ) * SmallSieveFinite.smallEuler ⌊w⌋₊)) *
    ((cutoffSurvivors (criticalLength C z) ⌊z⌋₊ a).card : ℝ)

theorem normalized_to_count {z w C c : ℝ} {a : ℕ → ℕ}
    (hz : 0 < log z) (hw : 1 < w) (hlogs : log (log z) / 2 ≤ log w)
    (hV : exp (-eulerMascheroniConstant) / (2 * log w) ≤ SmallSieveFinite.smallEuler ⌊w⌋₊)
    (hc : 0 < c) (hY : 0 < (criticalLength C z : ℝ)) (h : c ≤ normalizedCount C z w a) :
    c * exp (-eulerMascheroniConstant) / 4 * (criticalLength C z : ℝ) * log (log z) / (log z)^2 ≤
      ((cutoffSurvivors (criticalLength C z) ⌊z⌋₊ a).card : ℝ) := by
  have hl := log_pos hw
  have hv : 0 < SmallSieveFinite.smallEuler ⌊w⌋₊ := lt_of_lt_of_le (by positivity) hV
  let Y : ℝ := criticalLength C z
  have hp : 0 < Y := hY
  unfold normalizedCount at h
  calc
    _ ≤ c * exp (-eulerMascheroniConstant) / 4 * Y * (2 * log w) / (log z)^2 := by
      change _ * Y * _ / _ ≤ _
      gcongr
      linarith
    _ = c * Y * (exp (-eulerMascheroniConstant) / (2 * log w)) / (log z / log w)^2 := by
      field_simp
      norm_num
    _ ≤ c * Y * SmallSieveFinite.smallEuler ⌊w⌋₊ / (log z / log w)^2 := by gcongr
    _ ≤ _ := by
      dsimp [Y]
      field_simp at h ⊢
      linarith

theorem critical_of_normalized {C : ℝ} (hC : 0 < C) (w : ℝ → ℝ) (hw : Tendsto w atTop atTop)
    (hlog : Tendsto (fun z => log (w z) / log (log z)) atTop (𝓝 1))
    (P : ℝ → ℝ) (hpos : ∃ c : ℝ, 0 < c ∧ ∀ᶠ z : ℝ in atTop, c ≤ P z)
    (herr : ∀ ε : ℝ, 0 < ε → ∀ᶠ z : ℝ in atTop, ∀ a : ℕ → ℕ,
      P z - ε ≤ normalizedCount C z (w z) a) : CriticalLower C := by
  obtain ⟨c,hc,hp⟩ := hpos
  have hc' : 0 < c/2 := by positivity
  refine ⟨c/2 * exp (-eulerMascheroniConstant) / 4, by positivity, ?_⟩
  filter_upwards [critical_length_bounds hC, eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually_gt_atTop 1, hw.eventually ErdosInverseEuler.smallEuler_log_bounds,
    (tendsto_order.mp hlog).1 (1/2) (by norm_num), hp, herr _ hc'] with z hy hz hz1 hv hl hP he
  have hw1 : 1 < w z := by linarith [hv.1]
  have hl' := (lt_div_iff₀ (log_pos hz1)).mp hl
  have hz0 : 0 < z := by linarith
  have hY := lt_of_lt_of_le (by positivity : 0 < 2*z*√z) hy.1
  exact fun a => normalized_to_count (log_pos hz) hw1 (by linarith) hv.2.2.1 hc' hY
    (le_trans (by linarith) (he a))

end
end JacobsthalResearch
