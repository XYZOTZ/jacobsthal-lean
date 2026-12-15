import JacobsthalResearch.Critical

open Filter Real OAI.Erdos970.NumberTheoryLean.LargePrimeDeletion

namespace JacobsthalResearch

/-- 每个素数任意指定一个整数余数。被覆盖区间为从 b 开始的 H 个整数。 -/
def Covered (z : ℝ) (a : ℕ → ℤ) (b : ℤ) (H : ℕ) : Prop :=
  ∀ i : ℕ, i < H → ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ z ∧
    Int.ModEq (p : ℤ) (b + i) (a p)

theorem uncovered_of_survivor {Y : ℕ} {z : ℝ}
    (lower : ∀ r : ℕ → ℕ, 0 < (cutoffSurvivors Y ⌊z⌋₊ r).card)
    {a : ℕ → ℤ} {b : ℤ} {H : ℕ} (h : Covered z a b H) : H < Y := by
  let r := fun p : ℕ => divisibilityResidue (b - a p) p
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (lower r)
  obtain ⟨hiY, hav⟩ := mem_cutoffSurvivors.mp hi
  by_contra! hHY
  obtain ⟨p, hp, hpz, hmod⟩ := h i (hiY.trans_le hHY)
  apply hav p hp (Nat.le_floor hpz)
  apply (divisibility_iff_modEq (b - a p) hp.pos i).mp
  rw [Int.modEq_iff_dvd] at hmod
  rw [show b - a p + (i : ℤ) = -(a p - (b + i)) by ring]
  exact dvd_neg.mpr hmod

theorem cover_length_lt {C : ℝ} (hC : 0 < C) (lower : CriticalLower C) :
    ∀ᶠ z : ℝ in atTop, ∀ (a : ℕ → ℤ) (b : ℤ) (H : ℕ),
      Covered z a b H → (H : ℝ) < z ^ 2 / (log z) ^ C := by
  obtain ⟨c, hc, hl⟩ := lower
  filter_upwards [hl, critical_length_bounds hC, eventually_gt_atTop (1 : ℝ),
    tendsto_log_atTop.eventually_gt_atTop 1] with z hl hy hz hlog
  have hz0 : 0 < z := by linarith
  have hll := log_pos hlog
  have hY := lt_of_lt_of_le (by positivity : 0 < 2 * z * √z) hy.1
  have hp : ∀ r : ℕ → ℕ, 0 < (cutoffSurvivors (criticalLength C z) ⌊z⌋₊ r).card := by
    intro r
    have hl0 := log_pos hz
    have h := lt_of_lt_of_le (by positivity :
      0 < c * (criticalLength C z : ℝ) * log (log z) / (log z) ^ 2) (hl r)
    exact_mod_cast h
  intro a b H h
  exact lt_of_lt_of_le (by exact_mod_cast uncovered_of_survivor hp h :
    (H : ℝ) < (criticalLength C z : ℝ)) hy.2.1

end JacobsthalResearch
