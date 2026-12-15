import JacobsthalResearch.SieveModel

open Filter Real OAI.Erdos970 NumberTheoryLean LargePrimeDeletion

namespace JacobsthalResearch.Interval
noncomputable section

/-- 整数起点 b，区间为 b 到 b+H-1。 -/
def InBlock (S : Finset ℤ) (b : ℤ) (H : ℕ) : Prop :=
  ∀ n ∈ S, b ≤ n ∧ n < b + H

/-- 存在一类余数，其中至多有一个集合元素。 -/
def SparseAt (S : Finset ℤ) (p : ℕ) : Prop :=
  ∃ a : ℤ, (S.filter (fun n => Int.ModEq (p:ℤ) n a)).card ≤ 1

def Sparse (S : Finset ℤ) : Prop := ∀ p : ℕ, p.Prime → SparseAt S p

theorem sparseAt_mono {S T : Finset ℤ} {p : ℕ} (h : T ⊆ S) (hs : SparseAt S p) :
    SparseAt T p := by
  obtain ⟨a,ha⟩ := hs
  exact ⟨a, (Finset.card_le_card (Finset.filter_subset_filter _ h)).trans ha⟩

theorem sparse_mono {S T : Finset ℤ} (h : T ⊆ S) (hs : Sparse S) : Sparse T :=
  fun p hp => sparseAt_mono h (hs p hp)

theorem card_le_length {S : Finset ℤ} {b : ℤ} {H : ℕ} (h : InBlock S b H) :
    S.card ≤ H := by
  have hsub : S ⊆ Finset.Ico b (b+H) := fun n hn => Finset.mem_Ico.mpr (h n hn)
  simpa using Finset.card_le_card hsub

/-- 对任意余数选择，按素数删除例外点，再把区间平移至 1 到 H。 -/
theorem sparse_sieve {S : Finset ℤ} {b : ℤ} {H : ℕ} (h : InBlock S b H) (hs : Sparse S)
    {z : ℝ} (hz : 0 ≤ z) : ∃ A : ℕ → ℕ, (S.card:ℝ) ≤ Sieve.N H z A + z := by
  classical
  unfold Sparse SparseAt at hs
  choose! a ha using hs
  let A := fun p : ℕ => divisibilityResidue (b - 1 - a p) p
  let P := cutoffPrimes ⌊z⌋₊
  let F := fun p : ℕ => S.filter (fun n => Int.ModEq (p:ℤ) n (a p))
  let U := P.biUnion F
  have hU : U.card ≤ P.card := by
    refine Finset.card_biUnion_le.trans ?_
    simpa using (Finset.sum_le_sum (s := P) (f := fun p => (F p).card) (g := fun _ => 1)
      fun p hp => ha p (mem_cutoffPrimes.mp hp).1)
  have hP : P.card ≤ ⌊z⌋₊ := by
    have hsub : P ⊆ Finset.Icc 1 ⌊z⌋₊ := fun p hp =>
      Finset.mem_Icc.mpr ⟨(mem_cutoffPrimes.mp hp).1.pos, (mem_cutoffPrimes.mp hp).2⟩
    simpa using Finset.card_le_card hsub
  let f := fun n : ℤ => (n-b+1).toNat
  have ht (n : ℤ) (hn : n ∈ S \ U) : b ≤ n ∧ n < b + H := h n (Finset.mem_sdiff.mp hn).1
  have hmap : (S \ U).card ≤ (Sieve.survivors H z A).card := by
    apply Finset.card_le_card_of_injOn f
    · intro n hn
      have hi := ht n hn
      rw [Finset.mem_coe, Sieve.mem_survivors]
      refine ⟨by dsimp [f]; omega, by dsimp [f]; omega, ?_⟩
      intro p hp hpz hm
      apply (Finset.mem_sdiff.mp hn).2
      refine Finset.mem_biUnion.mpr ⟨p, mem_cutoffPrimes.mpr ⟨hp,Nat.le_floor hpz⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hn).1,?_⟩
      have hd := (divisibility_iff_modEq (b-1-a p) hp.pos (f n)).mpr hm
      rw [Int.modEq_iff_dvd, show a p - n = -(b-1-a p + (f n:ℤ)) by dsimp [f]; omega]
      exact dvd_neg.mpr hd
    · intro n hn m hm he
      have h₁ := ht n hn
      have h₂ := ht m hm
      dsimp [f] at he
      omega
  have hsum : S.card ≤ Sieve.N H z A + ⌊z⌋₊ := by
    have hsd : S.card ≤ (S \ U).card + U.card := Finset.card_le_card_sdiff_add_card
    exact hsd.trans (Nat.add_le_add hmap (hU.trans hP))
  exact ⟨A, (show (S.card:ℝ) ≤ (Sieve.N H z A:ℝ) + (⌊z⌋₊:ℝ) by exact_mod_cast hsum).trans
    (add_le_add_right (Nat.floor_le hz) _)⟩

end
end JacobsthalResearch.Interval
