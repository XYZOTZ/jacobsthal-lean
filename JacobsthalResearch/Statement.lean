import JacobsthalResearch.ShiftedResult

open scoped Asymptotics

namespace JacobsthalResearch

/-- 直接展开全部量词。常数和门槛不依赖于模数及区间起点。 -/
theorem all_integer_intervals :
    ∃ D : ℝ, 0 < D ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ m : ℕ,
      0 < m ∧
      (m : ℝ) ≤ D * (k : ℝ)^2 /
        ((Real.log (k : ℝ)) ^ ((3507 / 20000 : ℚ) : ℝ) *
          (Real.log (Real.log (k : ℝ)))^2) ∧
      ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
        ∀ a : ℤ, ∃ i : ℕ, i < m ∧ Nat.Coprime (a + i).natAbs n := by
  obtain ⟨D,hD,he⟩ := improved_jacobsthal
  obtain ⟨k₀,hk⟩ := Filter.eventually_atTop.mp he
  refine ⟨D,hD,k₀,?_⟩
  intro k h
  obtain ⟨m,hb,hu⟩ := hk k h
  obtain ⟨i,hi,_⟩ := hb 1 (by decide) (by simp) 0
  exact ⟨m, (Nat.zero_le i).trans_lt hi, hu, hb⟩

/-- 传统的渐近记号，函数 h 在 Semantics 中证明为实际取到的最大值。 -/
theorem jacobsthal_isBigO :
    (fun k : ℕ => (h k : ℝ)) =O[Filter.atTop]
      (fun k : ℕ => (k : ℝ)^2 /
        ((Real.log (k : ℝ)) ^ ((3507 / 20000 : ℚ) : ℝ) *
          (Real.log (Real.log (k : ℝ)))^2)) := by
  obtain ⟨D,hD,he⟩ := h_017535
  refine Asymptotics.IsBigO.of_bound D ?_
  filter_upwards [he] with k hk
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs]
  rw [mul_div_assoc] at hk
  exact hk.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hD.le)

end JacobsthalResearch
