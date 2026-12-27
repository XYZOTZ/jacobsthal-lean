import ResidueMoments160
import Mathlib
open Finset
open scoped BigOperators
namespace JacobsthalQueue.ColumnJointMoments
noncomputable section
variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Actual number of positions in the fixed presieved set hit by all
residue conditions of a column. -/
def hitPositions (S : Finset ℕ) (q : P → ℕ) (I : Finset P) (ω : ∀ p, Fin (q p)) : Finset ℕ :=
  S.filter fun n => ∀ p ∈ I, n % q p = (ω p).val

/-- Allowed residues can be unrestricted, fixed singletons, or constrained
sets; no independence assumption on column overlaps. -/
def positionChoices {m : ℕ} (q : P → ℕ) (A : ∀ p, Finset (Fin (q p)))
    (I : Fin m → Finset P) (x : Fin m → ℕ) (p : P) : Finset (Fin (q p)) :=
  (A p).filter fun a => ∀ j, p ∈ I j → x j % q p = a.val

def compatibleAssignments {m : ℕ} (q : P → ℕ) (A : ∀ p, Finset (Fin (q p)))
    (I : Fin m → Finset P) (x : Fin m → ℕ) : Finset (∀ p, Fin (q p)) :=
  Fintype.piFinset (positionChoices q A I x)

theorem assignment_mem {m : ℕ} (q : P → ℕ) (A : ∀ p, Finset (Fin (q p)))
    (I : Fin m → Finset P) (x : Fin m → ℕ) (ω : ∀ p, Fin (q p)) :
    ω ∈ compatibleAssignments q A I x ↔
      ω ∈ Fintype.piFinset A ∧ ∀ j p, p ∈ I j → x j % q p = (ω p).val := by
  rw [compatibleAssignments,Fintype.mem_piFinset,Fintype.mem_piFinset]
  simp only [positionChoices,mem_filter]
  exact ⟨fun h => ⟨fun p => (h p).1,fun j p => (h p).2 j⟩,
    fun h p => ⟨h.1 p,fun j => h.2 j p⟩⟩

theorem assignment_card {m : ℕ} (q : P → ℕ) (A : ∀ p, Finset (Fin (q p)))
    (I : Fin m → Finset P) (x : Fin m → ℕ) :
    (compatibleAssignments q A I x).card = ∏ p, (positionChoices q A I x p).card := by
  rw [compatibleAssignments,Fintype.card_piFinset]

omit [Fintype P] in
theorem used_card_le_one {m : ℕ} (q : P → ℕ) (A : ∀ p, Finset (Fin (q p)))
    (I : Fin m → Finset P) (x : Fin m → ℕ) (p : P) (hp : ∃ j, p ∈ I j) :
    (positionChoices q A I x p).card ≤ 1 := by
  obtain ⟨j,hj⟩ := hp
  apply Finset.card_le_one.mpr
  intro a ha b hb
  apply Fin.ext
  exact ((mem_filter.mp ha).2 j hj).symm.trans ((mem_filter.mp hb).2 j hj)

omit [Fintype P] in
theorem unused_choices {m : ℕ} (q : P → ℕ) (A : ∀ p, Finset (Fin (q p)))
    (I : Fin m → Finset P) (x : Fin m → ℕ) (p : P) (hp : ∀ j, p ∉ I j) :
    positionChoices q A I x p = A p := by
  ext a
  simp [positionChoices,hp]

omit [Fintype P] in
theorem used_choices_card {m : ℕ} (q : P → ℕ) (A : ∀ p, Finset (Fin (q p)))
    (I : Fin m → Finset P) (x : Fin m → ℕ) (p : P) (hp : ∃ j, p ∈ I j) :
    (positionChoices q A I x p).card = if ∃ a ∈ A p, ∀ j, p ∈ I j → x j % q p = a.val then 1 else 0 := by
  split_ifs with h
  · obtain ⟨a,ha,hc⟩ := h
    have hpos : 0 < (positionChoices q A I x p).card := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hc⟩⟩
    have hle := used_card_le_one q A I x p hp
    omega
  · apply card_eq_zero.mpr
    ext a
    simp [positionChoices]
    intro ha
    by_contra! hh
    exact h ⟨a,ha,hh⟩

theorem position_product {m : ℕ} (S : Finset ℕ) (q : P → ℕ)
    (I : Fin m → Finset P) (ω : ∀ p, Fin (q p)) :
    (∏ j, (hitPositions S q (I j) ω).card) =
      ((Fintype.piFinset (fun _ : Fin m => S)).filter (fun x => ∀ j p, p ∈ I j → x j % q p = (ω p).val)).card := by
  have eq : (Fintype.piFinset (fun _ : Fin m => S)).filter
      (fun x => ∀ j p, p ∈ I j → x j % q p = (ω p).val) =
      Fintype.piFinset (fun j => hitPositions S q (I j) ω) := by
    ext x
    simp only [mem_filter,Fintype.mem_piFinset,hitPositions]
    constructor
    · exact fun h j => ⟨h.1 j,h.2 j⟩
    · exact fun h => ⟨fun j => (h j).1,fun j => (h j).2⟩
  rw [eq,Fintype.card_piFinset]

/-- Exact arbitrary joint raw column moment. The independent assignments
are exactly the product over allowed residue sets. All repeated moduli
and all repeated position choices are retained with their true overlaps. -/
theorem joint_raw_moment (m : ℕ) (S : Finset ℕ) (q : P → ℕ)
    (A : ∀ p, Finset (Fin (q p))) (I : Fin m → Finset P) :
    ∑ ω ∈ Fintype.piFinset A, ∏ j, (hitPositions S q (I j) ω).card =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin m => S), ∏ p, (positionChoices q A I x p).card := by
  let T := Fintype.piFinset (fun _ : Fin m => S)
  have row (ω : ∀ p,Fin (q p)) :
      (∏ j, (hitPositions S q (I j) ω).card) =
        ∑ x ∈ T, if ∀ j p, p ∈ I j → x j % q p = (ω p).val then (1:ℕ) else 0 := by
    rw [position_product,← Finset.sum_filter]
    simp [T]
  calc
    _ = ∑ ω ∈ Fintype.piFinset A, ∑ x ∈ T, if ∀ j p, p ∈ I j → x j % q p = (ω p).val then (1:ℕ) else 0 := Finset.sum_congr rfl (fun ω _ => row ω)
    _ = ∑ x ∈ T, ∑ ω ∈ Fintype.piFinset A, if ∀ j p, p ∈ I j → x j % q p = (ω p).val then (1:ℕ) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter]
      have eq : (Fintype.piFinset A).filter (fun ω => ∀ j p, p ∈ I j → x j % q p = (ω p).val) = compatibleAssignments q A I x := by
        ext ω
        simp [assignment_mem]
      rw [eq]
      simpa using assignment_card q A I x
end
end JacobsthalQueue.ColumnJointMoments


