import JacobsthalResearch.Target
import OAI.NumberTheory.Jacobsthal.Conclusions.JacobsthalFinite

open Filter Real OAI.Erdos970.NumberTheoryLean
open Targets JacobsthalFinite

namespace JacobsthalResearch
noncomputable section

def validLengths (n : ℕ) : Set ℕ :=
  {m | 0 < m ∧ ∀ a : ℤ, ∃ i : ℕ, i < m ∧ (a + i).natAbs.Coprime n}

def j (n : ℕ) : ℕ := sInf (validLengths n)

def values (k : ℕ) : Set ℕ :=
  {r | ∃ n : ℕ, 0 < n ∧ n.primeFactors.card ≤ k ∧ j n = r}

def h (k : ℕ) : ℕ := sSup (values k)

theorem valid_of_bound {k m n : ℕ} (hb : IsJacobsthalBound k m)
    (hn : 0 < n) (hcard : n.primeFactors.card ≤ k) : m ∈ validLengths n := by
  obtain ⟨i, hi, _⟩ := hb n hn hcard 0
  exact ⟨Nat.zero_le i |>.trans_lt hi, hb n hn hcard⟩

theorem j_isLeast {n : ℕ} (hn : 0 < n) : IsLeast (validLengths n) (j n) := by
  obtain ⟨m, hm⟩ := exists_isJacobsthalBound n.primeFactors.card
  have hne : (validLengths n).Nonempty := ⟨m, valid_of_bound hm hn le_rfl⟩
  exact ⟨Nat.sInf_mem hne, fun _ ht => csInf_le (OrderBot.bddBelow _) ht⟩

theorem h_isGreatest (k : ℕ) : IsGreatest (values k) (h k) := by
  obtain ⟨m, hm⟩ := exists_isJacobsthalBound k
  have hne : (values k).Nonempty := ⟨j 1, 1, by decide, by simp, rfl⟩
  have hb : BddAbove (values k) := by
    refine ⟨m, ?_⟩
    rintro r ⟨n, hn, hc, rfl⟩
    exact (j_isLeast hn).2 (valid_of_bound hm hn hc)
  exact ⟨Nat.sSup_mem hne hb, fun _ ht => le_csSup hb ht⟩

theorem bound_iff_h_le (k m : ℕ) : IsJacobsthalBound k m ↔ h k ≤ m := by
  constructor
  · intro ht
    obtain ⟨n, hn, hc, he⟩ := (h_isGreatest k).1
    rw [← he]
    exact (j_isLeast hn).2 (valid_of_bound ht hn hc)
  · intro ht n hn hc a
    have hle : j n ≤ h k := (h_isGreatest k).2 ⟨n, hn, hc, rfl⟩
    obtain ⟨i, hi, hx⟩ := (j_isLeast hn).1.2 a
    exact ⟨i, hi.trans_le (hle.trans ht), hx⟩

theorem improved_iff_h :
    ImprovedJacobsthal ↔
      ∃ D : ℝ, 0 < D ∧ ∀ᶠ k : ℕ in atTop,
        (h k : ℝ) ≤ D * (k : ℝ) ^ 2 /
          ((log (k : ℝ)) ^ ((3507 / 20000 : ℚ) : ℝ) * log (log (k : ℝ)) ^ 2) := by
  constructor
  · rintro ⟨D, hD, ht⟩
    refine ⟨D, hD, ?_⟩
    filter_upwards [ht] with k hk
    obtain ⟨m, hm, hle⟩ := hk
    exact (Nat.cast_le.mpr ((bound_iff_h_le k m).mp hm)).trans hle
  · rintro ⟨D, hD, ht⟩
    refine ⟨D, hD, ?_⟩
    filter_upwards [ht] with k hk
    exact ⟨h k, (bound_iff_h_le k _).mpr le_rfl, hk⟩

end
end JacobsthalResearch
