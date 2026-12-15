import JacobsthalResearch.Semantics

open Finset OAI.Erdos970.NumberTheoryLean.Targets

namespace JacobsthalResearch
noncomputable section

/-- 至多 k 个不同素数各选一个余数，覆盖从 b 开始的 m 个整数。 -/
def CanCover (k m : ℕ) (b : ℤ) : Prop :=
  ∃ S : Finset ℕ, S.card ≤ k ∧ (∀ p ∈ S, p.Prime) ∧
    ∃ A : ℕ → ℤ, ∀ i : ℕ, i < m → ∃ p ∈ S, Int.ModEq (p:ℤ) (b+i) (A p)

theorem joint_residue {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) (A : ℕ → ℤ) :
    ∃ t : ℤ, ∀ p ∈ S, Int.ModEq (p:ℤ) t (A p) := by
  have hn (p : ℕ) (hp : p ∈ S) : (id p : ℕ) ≠ 0 := (hs p hp).ne_zero
  have hc : Set.Pairwise (S : Set ℕ) (fun p q => Nat.Coprime (id p) (id q)) :=
    fun p hp q hq hne => (Nat.coprime_primes (hs p hp) (hs q hq)).mpr hne
  let t := Nat.chineseRemainderOfFinset (fun p : ℕ => (A p % p).toNat) id S hn hc
  refine ⟨t.val,fun p hp => ?_⟩
  have ht := Int.natCast_modEq_iff.mpr (t.property p hp)
  have hp' : (p:ℤ) ≠ 0 := by exact_mod_cast (hs p hp).ne_zero
  rw [Int.toNat_of_nonneg (Int.emod_nonneg (A p) hp')] at ht
  exact ht.trans (Int.mod_modEq (A p) p)

/-- 对每个起点都精确刻画可覆盖的长度，允许任意整数余数。 -/
theorem canCover_iff (k m : ℕ) (b : ℤ) : CanCover k m b ↔ m < h k := by
  constructor
  · rintro ⟨S,hc,hs,A,ha⟩
    obtain ⟨t,ht⟩ := joint_residue hs A
    apply lt_of_not_ge
    intro hm
    have hn : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p hp => (hs p hp).pos)
    obtain ⟨i,hi,hi'⟩ := (bound_iff_h_le k m).mpr hm _ hn
      (by rw [Nat.primeFactors_prod hs]; exact hc) (b-t)
    obtain ⟨p,hp,hpi⟩ := ha i hi
    have hd := ((ht p hp).trans hpi.symm).dvd
    rw [show b+i-t = b-t+i by ring] at hd
    exact (hs p hp).coprime_iff_not_dvd.mp
      (Nat.coprime_prod_right_iff.mp hi' p hp).symm (Int.natCast_dvd.mp hd)
  · intro hm
    have hn : ¬ IsJacobsthalBound k m := mt (bound_iff_h_le k m).mp hm.not_ge
    unfold IsJacobsthalBound at hn
    push Not at hn
    obtain ⟨n,hn,hc,a,ha⟩ := hn
    refine ⟨n.primeFactors,hc,fun _ hp => Nat.prime_of_mem_primeFactors hp,fun _ => b-a,?_⟩
    intro i hi
    by_contra hnone
    apply ha i hi
    apply Nat.coprime_of_dvd
    intro p hp hd hd'
    refine hnone ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd',hn.ne'⟩,?_⟩
    rw [Int.modEq_iff_dvd,show b-a-(b+i) = -(a+i) by ring,dvd_neg]
    exact Int.natCast_dvd.mpr hd

theorem h_pos (k : ℕ) : 0 < h k := by
  obtain ⟨i,hi,_⟩ := (bound_iff_h_le k _).mpr le_rfl 1 (by decide) (by simp) 0
  exact (Nat.zero_le i).trans_lt hi

theorem longest_prime_cover (k : ℕ) (b : ℤ) :
    IsGreatest {m : ℕ | CanCover k m b} (h k - 1) := by
  have hp := h_pos k
  constructor
  · exact (canCover_iff k _ b).mpr (by omega)
  · intro m hm
    have hlt := (canCover_iff k m b).mp hm
    omega

end
end JacobsthalResearch
