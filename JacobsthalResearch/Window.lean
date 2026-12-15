import JacobsthalResearch.GateComparison
import OAI.NumberTheory.Jacobsthal.Primes.PrimeRatioBins

open Filter Real OAI.Erdos970.NumberTheoryLean FinitePathGeometry
open scoped Topology

namespace JacobsthalResearch

/-- 仅算术估计需要这个区间。大于 7/3 的系数由单调性处理。 -/
class ArithmeticGate where
  u : ℝ
  h₂ : 2 ≤ u
  h₇ : u ≤ 7/3

namespace ArithmeticGate
variable [g : ArithmeticGate]

scoped instance toGate : Gate where
  u := g.u
  h₂ := g.h₂
  h₃ := by linarith [g.h₇]

scoped instance toShortGate : ShortGate where
  small := by
    change log g.u < 1
    rw [Real.log_lt_iff_lt_exp (by linarith [g.h₂])]
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1) 3
    norm_num [Finset.sum_range_succ] at h
    linarith [g.h₇]

end ArithmeticGate

class Window where
  Y : ℝ → ℕ
  growth : Tendsto (fun z => log (Y z : ℝ) / log z) atTop (𝓝 2)
  upper : ∀ {z : ℝ}, 0 ≤ z → (Y z : ℝ) ≤ z^((21:ℝ)/10)
  i : Side
  a : ℝ
  ha : 0 < a
  ha1 : a ≤ 1

theorem length_bounds {Y : ℝ → ℕ} (h : Tendsto (fun z => log (Y z : ℝ) / log z) atTop (𝓝 2)) :
    ∀ᶠ z : ℝ in atTop, z^((3:ℝ)/2) ≤ (Y z : ℝ) ∧ (Y z : ℝ) ≤ z^((21:ℝ)/10) := by
  filter_upwards [(tendsto_order.mp h).1 (3/2) (by norm_num),
    (tendsto_order.mp h).2 (21/10) (by norm_num),eventually_gt_atTop (1:ℝ)] with z hl hu hz
  have hz' : 0 < z := by linarith
  have hlog := log_pos hz
  have h1 := (lt_div_iff₀ hlog).mp hl
  have h2 := (div_lt_iff₀ hlog).mp hu
  have hy : 0 < (Y z : ℝ) := by
    by_contra! hn
    have he := le_antisymm hn (Nat.cast_nonneg _)
    rw [he, log_zero] at h1
    linarith
  rw [← Real.log_le_log_iff (rpow_pos_of_pos hz' _) hy,
    ← Real.log_le_log_iff hy (rpow_pos_of_pos hz' _),log_rpow hz',log_rpow hz']
  exact ⟨h1.le,h2.le⟩

noncomputable def boundedLength (Y : ℝ → ℕ) (z : ℝ) := min (Y z) ⌊z ^ ((21:ℝ)/10)⌋₊

theorem boundedLength_eq {Y : ℝ → ℕ} (h : Tendsto (fun z => log (Y z : ℝ) / log z) atTop (𝓝 2)) :
    boundedLength Y =ᶠ[atTop] Y := by
  filter_upwards [length_bounds h] with z hz
  exact min_eq_left (Nat.le_floor hz.2)

@[instance_reducible] noncomputable def Window.of {Y : ℝ → ℕ}
    (h : Tendsto (fun z => log (Y z : ℝ) / log z) atTop (𝓝 2)) (i : Side)
    (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) : Window where
  Y := boundedLength Y
  growth := h.congr' (by filter_upwards [boundedLength_eq h] with z hz; rw [hz])
  upper := by
    intro z hz
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (Real.rpow_nonneg hz _))
  i := i
  a := a
  ha := ha
  ha1 := ha1

end JacobsthalResearch
