import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! §169.2: finite survivor-to-coprime bridge, with signed integer starts.
The surviving set may be any certified subset; the deletion rows include
all prime factors above the chosen cutoff. No probabilistic approximation. -/
open scoped BigOperators
namespace JacobsthalQueue

def largeRows (n z : ℕ) := n.primeFactors.filter (z < ·)
def divisibleRows (S : Finset ℕ) (a : ℤ) (p : ℕ) :=
  S.filter fun (i : ℕ) => p ∣ (a+(i:ℤ)).natAbs

theorem survivor_to_coprime {S : Finset ℕ} {n z m : ℕ} (hn : 0 < n) (a : ℤ)
    (hin : S ⊆ Finset.range m)
    (hsmall : ∀ i ∈ S, ∀ p ∈ n.primeFactors, p ≤ z → ¬p ∣ (a+(i:ℤ)).natAbs)
    (hcount : (∑ p ∈ largeRows n z, (divisibleRows S a p).card) < S.card) :
    ∃ i : ℕ, i < m ∧ (a+(i:ℤ)).natAbs.Coprime n := by
  classical
  by_contra! h
  have hcover : S ⊆ (largeRows n z).biUnion (divisibleRows S a) := by
    intro i hi
    have hnc := h i (Finset.mem_range.mp (hin hi))
    obtain ⟨p,hp,hpi,hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hmem := Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.ne'⟩
    have hbig : z < p := lt_of_not_ge (fun hz => hsmall i hi p hmem hz hpi)
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨hmem,hbig⟩,
      Finset.mem_filter.mpr ⟨hi,hpi⟩⟩
  have hle : ((largeRows n z).biUnion (divisibleRows S a)).card ≤
      ∑ p ∈ largeRows n z, (divisibleRows S a p).card := by
    exact Finset.card_biUnion_le
  exact (not_lt_of_ge ((Finset.card_le_card hcover).trans hle)) hcount

theorem per_prime_budget {S : Finset ℕ} {n z m k B : ℕ} (hn : 0 < n) (a : ℤ)
    (hin : S ⊆ Finset.range m) (hk : n.primeFactors.card ≤ k)
    (hsmall : ∀ i ∈ S, ∀ p ∈ n.primeFactors, p ≤ z → ¬p ∣ (a+(i:ℤ)).natAbs)
    (hlarge : ∀ p ∈ largeRows n z, (divisibleRows S a p).card ≤ B)
    (hmargin : k*B < S.card) :
    ∃ i : ℕ, i < m ∧ (a+(i:ℤ)).natAbs.Coprime n := by
  apply survivor_to_coprime hn a hin hsmall
  calc
    _ ≤ ∑ _p ∈ largeRows n z, B := Finset.sum_le_sum hlarge
    _ = (largeRows n z).card*B := by simp
    _ ≤ k*B := Nat.mul_le_mul_right B
      ((Finset.card_le_card (Finset.filter_subset _ _)).trans hk)
    _ < _ := hmargin

end JacobsthalQueue