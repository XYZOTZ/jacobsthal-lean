import DotJac20261227.Eq1946RelativeMoments

open Finset
open scoped BigOperators
namespace DotJac20261227.Eq1946RowEvents
noncomputable section
open DotJac20261227.Eq1939SourceVariance DotJac20261227.Eq232IndependentDensity
open DotJac20261227.Eq1944Integrated DotJac20261227.Eq232ActualH
open DotJac20261227.Eq1946RelativeMoments
open JacobsthalQueue.ColumnJointMoments JacobsthalQueue.ColumnExpectation
set_option maxHeartbeats 5000000

variable {P : Type*} [Fintype P] [LinearOrder P]

abbrev Row (m : ℕ) (P : Type*) := (Fin m→P) × ℕ

def rowEvent {m : ℕ} {U : Type*} (S : U→Finset ℕ) (q : P→ℕ)
    (r : Row m P) (ω : U × (∀p,Fin (q p))) : Prop :=
  r.2∈hitPositions (S ω.1) q (col r.1) ω.2

/-- Every conjunction in the actual W or H moment is either empty or one
single fixed class per used prime, plus at most k distinct membership
conditions in S. Overlapping primes need not occur at the same index. -/
theorem joint_class {m k : ℕ} {U : Type*} (S : U→Finset ℕ) (q : P→ℕ)
    (r : Fin k→Row m P) :
    (∀ω : U × (∀p,Fin (q p)),¬∀i,rowEvent S q (r i) ω) ∨
    ∃ (X : Finset ℕ) (C : Finset P) (fix : ∀p,Fin (q p)),
      X.card≤k ∧ C.card≤k*m ∧
      ∀ω : U × (∀p,Fin (q p)),(∀i,rowEvent S q (r i) ω) ↔
        ((∀j∈X,j∈S ω.1) ∧ ∀p∈C,ω.2 p=fix p) := by
  classical
  by_cases h : ∃ω : U × (∀p,Fin (q p)),∀i,rowEvent S q (r i) ω
  · right
    obtain ⟨ω0,hω0⟩:=h
    let X := (univ : Finset (Fin k)).image (fun i=>(r i).2)
    let C := (univ : Finset (Fin k)).biUnion (fun i=>col (r i).1)
    have hX : X.card≤k := by simpa [X] using (card_image_le (s:=(univ : Finset (Fin k))) (f:=fun i=>(r i).2))
    have hC : C.card≤k*m := by
      apply card_biUnion_le.trans
      calc
        _ ≤ ∑_i : Fin k,m := sum_le_sum (fun i _=>by simpa [col] using (card_image_le (s:=(univ : Finset (Fin m))) (f:=(r i).1)))
        _ = _ := by simp
    refine ⟨X,C,ω0.2,hX,hC,?_⟩
    intro ω
    constructor
    · intro hh
      constructor
      · intro j hj
        obtain ⟨i,_,rfl⟩ := mem_image.mp hj
        exact (mem_filter.mp (hh i)).1
      · intro p hp
        obtain ⟨i,_,hi⟩:=mem_biUnion.mp hp
        have h1 := (mem_filter.mp (hh i)).2 p hi
        have h2 := (mem_filter.mp (hω0 i)).2 p hi
        apply Fin.ext
        exact h1.symm.trans h2
    · rintro ⟨hX',hC'⟩ i
      apply mem_filter.mpr
      refine ⟨hX' _ (mem_image_of_mem _ (mem_univ i)),?_⟩
      intro p hp
      have he := hC' p (mem_biUnion.mpr ⟨i,mem_univ _,hp⟩)
      rw [he]
      exact (mem_filter.mp (hω0 i)).2 p hp
  · left
    exact fun ω hh=>h ⟨ω,hh⟩

/-- Source W, precisely a sum over actual finite rows, with all the random
small-prime exclusions in the shared observed population. -/
theorem W_as_rows {G : ℕ} (D : Columns (P:=P) G) (J : ℕ) (A : Finset ℕ)
    (q : P→ℕ) (Δ : P→ℝ) (ω : Eq1939SourceVariance.Small A × (∀p,Fin (q p))) :
    Wobs D J A q Δ ω = obs (D.family ×ˢ range J)
      (fun r=>∏p∈col r.1,Δ p) (rowEvent (survivorCount J A) q) ω := by
  classical
  unfold Wobs obs Z
  rw [sum_product]
  apply sum_congr rfl
  intro f _
  let R:=hitPositions (survivorCount J A ω.1) q (col f) ω.2
  have he : (range J).filter (fun j => rowEvent (survivorCount J A) q (f,j) ω)=R := by
    ext j
    rw [mem_filter]
    change j ∈ range J ∧ j∈R ↔ j∈R
    exact ⟨fun h=>h.2,fun h=>⟨(mem_filter.mp (mem_filter.mp h).1).1,h⟩⟩
  rw [←sum_filter,he]
  simp only [sum_const,nsmul_eq_mul]
  ring

/-- Source H does not carry the S exclusions. Its extra fixed b mod t
is exactly part of the set of allowed integer rows. -/
theorem H_as_rows {G : ℕ} (Y : HTest (P:=P) G) (J : ℕ) (A : Finset ℕ)
    (q : P→ℕ) (Δ : P→ℝ) (ω : Eq1939SourceVariance.Small A × (∀p,Fin (q p))) :
    Hobs Y J A q Δ ω = obs (Y.D.family ×ˢ testedPositions J Y.t Y.b)
      (fun r=>Y.extra*(∏p∈col r.1,Δ p)) (rowEvent (fun _ : Eq1939SourceVariance.Small A=>testedPositions J Y.t Y.b) q) ω := by
  classical
  unfold Hobs H obs
  rw [mul_sum,sum_product]
  apply sum_congr rfl
  intro f _
  let R:=hitPositions (testedPositions J Y.t Y.b) q (col f) ω.2
  have he : (testedPositions J Y.t Y.b).filter (fun j=>rowEvent (fun _ : Eq1939SourceVariance.Small A=>testedPositions J Y.t Y.b) q (f,j) ω)=R := by
    ext j
    rw [mem_filter]
    change j∈testedPositions J Y.t Y.b ∧ j∈R ↔ j∈R
    exact ⟨fun h=>h.2,fun h=>⟨(mem_filter.mp h).1,h⟩⟩
  rw [←sum_filter,he]
  simp only [sum_const,nsmul_eq_mul]
  ring

end
end DotJac20261227.Eq1946RowEvents
#print axioms DotJac20261227.Eq1946RowEvents.joint_class
#print axioms DotJac20261227.Eq1946RowEvents.W_as_rows
#print axioms DotJac20261227.Eq1946RowEvents.H_as_rows