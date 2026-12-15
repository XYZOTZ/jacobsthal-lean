import JacobsthalResearch.PaperProof
import JacobsthalResearch.GeneralTransfer
import JacobsthalResearch.DistanceResults
import JacobsthalResearch.Progressions
import JacobsthalResearch.Diameter

open Filter Real
open scoped Asymptotics

namespace JacobsthalResearch.Paper

/-- 两个筛法命题和 Jacobsthal 主目标均无待补充输入。 -/
theorem sieve_and_jacobsthal : Theorem199 ∧ Lemma200 ∧ ImprovedJacobsthal :=
  ⟨theorem199,lemma200,Sieve.corollary203⟩

/-- 独立展开目标的量词，k 的阈值在正整数模数和任意整数起点之前。 -/
theorem all_integer_intervals :
    ∃ D : ℝ, 0 < D ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ m : ℕ,
      0 < m ∧
      (m : ℝ) ≤ D * (k : ℝ)^2 /
        ((log (k : ℝ)) ^ ((3507 / 20000 : ℚ) : ℝ) * (log (log (k : ℝ)))^2) ∧
      ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
        ∀ a : ℤ, ∃ i : ℕ, i < m ∧ Nat.Coprime (a+i).natAbs n := by
  obtain ⟨D,hD,he⟩ := Sieve.corollary203
  obtain ⟨k₀,hk⟩ := Filter.eventually_atTop.mp he
  refine ⟨D,hD,k₀,?_⟩
  intro k h
  obtain ⟨m,hb,hu⟩ := hk k h
  obtain ⟨i,hi,_⟩ := hb 1 (by decide) (by simp) 0
  exact ⟨m,(Nat.zero_le i).trans_lt hi,hu,hb⟩

theorem jacobsthal_isBigO :
    (fun k : ℕ => (h k : ℝ)) =O[atTop]
      (fun k : ℕ => (k:ℝ)^2 / ((log k)^((3507/20000:ℚ):ℝ) * log (log k)^2)) := by
  have hh := Sieve.h_power (C := 43507/20000) (u := 2219/1000)
    (by norm_num) (by norm_num) (by norm_num) (by linarith [fixed_margin])
  rw [show (43507:ℝ)/20000-2 = ((3507/20000:ℚ):ℝ) by norm_num] at hh
  exact hh

theorem coverage :
    ∀ᶠ z : ℝ in atTop, ∀ (a : ℕ → ℤ) (b : ℤ) (H : ℕ),
      (∀ i : ℕ, i < H → ∃ p : ℕ, p.Prime ∧ (p:ℝ) ≤ z ∧ Int.ModEq (p:ℤ) (b+i) (a p)) →
        (H:ℝ) < z^2 / (log z)^((43507/20000:ℚ):ℝ) := by
  rw [show ((43507/20000:ℚ):ℝ) = (43507:ℝ)/20000 by norm_num]
  exact Sieve.cover_of_coefficient (u := 2219/1000)
    (by norm_num) (by norm_num) (by norm_num) (by linarith [fixed_margin])

end JacobsthalResearch.Paper
