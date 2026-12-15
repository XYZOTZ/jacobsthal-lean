import JacobsthalResearch.Peak

/- 直接用整数端点和整数最大公因数核对上界。陈述只使用 Lean 与 Mathlib 的符号。 -/
theorem Review.integer_interval :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
    ∀ a : ℤ, ∃ x : ℤ, a ≤ x ∧
      ((x - a : ℤ) : ℝ) < (k : ℝ)^2 /
        ((Real.log (k : ℝ)) ^ ((3507 / 20000 : ℚ) : ℝ) *
          (Real.log (Real.log (k : ℝ)))^2) ∧
      Int.gcd x (n : ℤ) = 1 := by
  obtain ⟨k₀,h⟩ := Filter.eventually_atTop.mp JacobsthalResearch.Paper.explicit_intervals
  refine ⟨k₀,?_⟩
  intro k hk n hn hp a
  obtain ⟨i,hi,hc⟩ := h k hk n hn hp a
  refine ⟨a+i,le_add_of_nonneg_right (Int.natCast_nonneg _),?_,?_⟩
  · rw [add_sub_cancel_left,Int.cast_natCast]
    have hv := Nat.floor_pos.mp ((Nat.zero_le _).trans_lt hi)
    exact (Nat.cast_lt.mpr hi).trans_le (Nat.floor_le (zero_le_one.trans hv))
  · change Nat.gcd (a+i).natAbs (n:ℤ).natAbs = 1
    rw [Int.natAbs_natCast]
    exact hc

#print Review.integer_interval
#print axioms Review.integer_interval

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for ax in ← collectAxioms ``Review.integer_interval do
    unless allowed.contains ax do throwError "不在许可范围内的公理 {ax}"
  logInfo "公理检查通过，共 1 项独立陈述"
