import DotJac20261227.Eq232ConditionalH
import DotJac20261227.Eq1944Column
import ColumnExpectation160

/-! Conditioning in (1945) is on the actual used primes. A feasible prefixStates
of hit rows fixes exactly those coordinates; no conditioning on the yet-unused
coordinates is secretly required. -/
open Finset
open scoped BigOperators
namespace DotJac20261227.Eq232Conditioning
noncomputable section
open JacobsthalQueue.ColumnJointMoments JacobsthalQueue.ConditionedColumn
open JacobsthalQueue.ColumnExpectation
open DotJac20261227.Eq232ActualH DotJac20261227.Eq232ConditionalH

variable {P C : Type*} [Fintype P] [DecidableEq P] [DecidableEq C]

def old (I : C→Finset P) : List (C×ℕ)→Finset P
  | []=>∅
  | x::l=>I x.1∪old I l

omit [Fintype P] [DecidableEq C] in
theorem mem_old (I : C→Finset P) (l : List (C×ℕ)) (p : P) :
    p∈old I l ↔ ∃i∈l,p∈I i.1 := by
  induction l with
  | nil => simp [old]
  | cons a l ih => simp [old,ih,or_and_right,exists_or]

def states (q : P→ℕ) (I : C→Finset P) (l : List (C×ℕ)) : Finset (∀p,Fin (q p)) :=
  @prefixStates _ _ (assignments q) (matchRow q I) (fun _ _ => Classical.propDecidable _) l

omit [DecidableEq C] in
theorem states_mem (q : P→ℕ) (I : C→Finset P) (l : List (C×ℕ)) (ω : ∀p,Fin (q p)) :
    ω ∈ states q I l ↔ ∀ i∈l,matchRow q I i ω := by
  classical
  induction l with
  | nil => simp [states,prefixStates,assignments]
  | cons i l ih =>
    change ω∈(states q I l).filter (matchRow q I i) ↔ _
    rw [mem_filter,ih]
    constructor
    · rintro ⟨hl,hi⟩ j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact hi
      · exact hl _ hj
    · exact fun h => ⟨fun j hj=>h _ (List.mem_cons_of_mem _ hj),h _ (by simp)⟩

omit [DecidableEq C] in
/-- Exact whole-state fiber of any feasible actual prefix, with empty prefix and repeated/overlapping coordinates included. -/
theorem prefix_rectangle (q : P→ℕ) (I : C→Finset P) (l : List (C×ℕ))
    (fixed : ∀p, Fin (q p)) (hf : fixed∈states q I l) :
    states q I l = Fintype.piFinset (allowed (old I l) fixed) := by
  classical
  ext ω
  rw [states_mem,Fintype.mem_piFinset]
  have hf' := (states_mem q I l fixed).mp hf
  constructor
  · intro hw p
    by_cases hp : p∈old I l
    · rw [allowed,ite_eq_left hp,mem_singleton]
      obtain ⟨i,hi,hp'⟩ := (mem_old I l p).mp hp
      exact Fin.ext ((hw i hi p hp').symm.trans (hf' i hi p hp'))
    · simp [allowed,hp]
  · intro hw i hi p hp
    have hp' : p∈old I l := (mem_old I l p).mpr ⟨i,hi,hp⟩
    have he := hw p
    rw [allowed,ite_eq_left hp',mem_singleton] at he
    rw [he]
    exact hf' i hi p hp

omit [Fintype P] [DecidableEq C] in
theorem old_card_le (I : C→Finset P) (l : List (C×ℕ)) (h : ℕ)
    (hcard : ∀ i∈l,(I i.1).card≤h) :
    (old I l).card ≤ l.length*h := by
  induction l with
  | nil => simp [old]
  | cons i l ih =>
    simp only [List.mem_cons] at hcard
    have hi:=ih (fun j hj => hcard j (Or.inr hj))
    have hj:=hcard i (Or.inl rfl)
    change (I i.1∪old I l).card ≤ (l.length+1)*h
    rw [Nat.add_mul,one_mul]
    exact (Finset.card_union_le _ _).trans (by omega)

/-- Every conditional prefixStates term in the raw moment can use a verified
whole-rectangle bound with the old-set size ≤ K*h only. Thus taking
conditional expectations at order K itself is no further assumption. -/
theorem H_moment_from_rectangles (J t b K h : ℕ) (q : P→ℕ)
    (G : Finset C) (I : C→Finset P) (d : C→ℝ) (e B : ℝ)
    (hd : ∀ i∈G,0≤d i) (he : 0≤e) (hB : 0≤B)
    (hcard : ∀i∈G,(I i).card≤h)
    (hrect : ∀ U : Finset P,U.card≤K*h → ∀ fixed : ∀p,Fin (q p),
      ∑ ω∈Fintype.piFinset (allowed U fixed), H J t b q G I d e ω ≤
      B*((Fintype.piFinset (allowed U fixed)).card:ℝ)) :
    ∑ ω∈assignments q, (H J t b q G I d e ω)^K ≤
       B^K*((assignments q).card:ℝ) := by
  classical
  unfold assignments
  apply real_H_chain J t b K q (fun _ => univ) G I d e B hd he hB
  dsimp only
  intro l hl hL
  change ∑ i∈G.product (testedPositions J t b),(e*d i.1)*((states q I (i::l)).card:ℝ) ≤
    B*((states q I l).card:ℝ)
  have hsum : ∑ i∈G.product (testedPositions J t b),
      (e*d i.1)*((states q I (i::l)).card:ℝ) =
    ∑ω∈states q I l,H J t b q G I d e ω := by
    simp_rw [H_eq_atoms,Eq232ConditionalH.val]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    change _ = ∑ω∈states q I l, if matchRow q I i ω then e*d i.1 else 0
    rw [← Finset.sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  rw [hsum]
  by_cases h0 : (states q I l).Nonempty
  · obtain ⟨fixed,hf⟩ := h0
    rw [prefix_rectangle q I l fixed hf]
    apply hrect _ _ fixed
    exact (old_card_le I l h (fun i hi=>hcard _ (mem_product.mp (hL i hi)).1)).trans
      (Nat.mul_le_mul_right h hl.le)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h0]

end
end DotJac20261227.Eq232Conditioning
#print axioms DotJac20261227.Eq232Conditioning.prefix_rectangle
#print axioms DotJac20261227.Eq232Conditioning.old_card_le
#print axioms DotJac20261227.Eq232Conditioning.H_moment_from_rectangles