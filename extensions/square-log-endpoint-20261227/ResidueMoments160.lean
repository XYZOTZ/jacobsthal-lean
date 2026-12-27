import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
open Finset
open scoped BigOperators
namespace JacobsthalQueue.ResidueMoments
noncomputable section
variable {P : Type*} [Fintype P] [DecidableEq P]

def hits {m : ℕ} (q : P→ℕ) (x : Fin m→ℕ) (p : P) : Finset (Fin (q p)) := univ.filter (fun a => ∃ j, x j % q p = a.val)
def choices {m : ℕ} (q : P→ℕ) (x : Fin m→ℕ) : Finset (∀ p, Fin (q p)) := Fintype.piFinset (fun p => univ \ hits q x p)
theorem mem_choices {m : ℕ} (q : P→ℕ) (x : Fin m→ℕ) (ω : ∀ p, Fin (q p)) : ω ∈ choices q x ↔ ∀ j p, x j % q p ≠ (ω p).val := by
  rw [choices,Fintype.mem_piFinset]
  simp only [mem_sdiff,hits,mem_filter,mem_univ,true_and,not_exists]
  exact ⟨fun h j p => h p j,fun h p j => h j p⟩
theorem card_choices {m : ℕ} (q : P→ℕ) (x : Fin m→ℕ) : (choices q x).card = ∏ p, (q p - (hits q x p).card) := by
  rw [choices,Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro p _
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]

def survivors (S : Finset ℕ) (q : P→ℕ) (ω : ∀ p, Fin (q p)) := S.filter fun n => ∀ p, n % q p ≠ (ω p).val

omit [DecidableEq P] in
theorem count_power {m : ℕ} (S : Finset ℕ) (q : P→ℕ) (ω : ∀ p, Fin (q p)) : ((survivors S q ω).card)^m = ((Fintype.piFinset (fun _ : Fin m => S)).filter fun x => ∀ j p, x j % q p ≠ (ω p).val).card := by
  have eq : (Fintype.piFinset (fun _ : Fin m => S)).filter (fun x => ∀ j p, x j % q p ≠ (ω p).val) = Fintype.piFinset (fun _ : Fin m => survivors S q ω) := by
    ext x
    simp only [mem_filter,Fintype.mem_piFinset,survivors]
    constructor
    · exact fun h j => ⟨h.1 j,h.2 j⟩
    · exact fun h => ⟨fun j => (h j).1,fun j => (h j).2⟩
  rw [eq,Fintype.card_piFinset]
  simp

theorem raw_moment (m : ℕ) (S : Finset ℕ) (q : P→ℕ) :
    ∑ ω : (∀ p,Fin (q p)), ((survivors S q ω).card)^m =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin m => S), ∏ p, (q p - (hits q x p).card) := by
  let T := Fintype.piFinset (fun _ : Fin m => S)
  have row (ω : ∀ p, Fin (q p)) :
      ((survivors S q ω).card)^m =
        ∑ x ∈ T, if ∀ j p, x j % q p ≠ (ω p).val then (1:ℕ) else 0 := by
    rw [count_power]
    rw [← Finset.sum_filter]
    simp [T]
  calc
    _ = ∑ ω : (∀ p,Fin (q p)), ∑ x ∈ T, if ∀ j p, x j % q p ≠ (ω p).val then (1:ℕ) else 0 := Finset.sum_congr rfl (fun ω _ => row ω)
    _ = ∑ x ∈ T, ∑ ω : (∀ p,Fin (q p)), if ∀ j p, x j % q p ≠ (ω p).val then (1:ℕ) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter]
      have eq : (univ : Finset (∀ p,Fin (q p))).filter (fun ω => ∀ j p, x j % q p ≠ (ω p).val) = choices q x := by
        ext ω
        simp [mem_choices]
      rw [eq]
      simpa using card_choices q x
end
end JacobsthalQueue.ResidueMoments

