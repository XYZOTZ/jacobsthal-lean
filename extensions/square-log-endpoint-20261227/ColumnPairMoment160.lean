import ColumnExpectation160
open Finset
open scoped BigOperators
namespace JacobsthalQueue.ColumnPairMoment
noncomputable section
open ColumnJointMoments ColumnExpectation
variable {P : Type*} [Fintype P] [DecidableEq P]

def twoColumns (I J : Finset P) (j : Fin 2) : Finset P := if j=0 then I else J

abbrev sameOnShared (q : P→ℕ) (I J : Finset P) (x : Fin 2→ℕ) : Prop :=
  ∀ p ∈ I ∩ J, x 0 % q p = x 1 % q p

def compatiblePairs (S : Finset ℕ) (q : P→ℕ) (I J : Finset P) : Finset (Fin 2→ℕ) :=
  (Fintype.piFinset (fun _ => S)).filter (sameOnShared q I J)

/-- For two overlapping columns, the only compatibility condition is
agreement of the two positions modulo every shared selected modulus. -/
theorem pair_choices_product (q : P→ℕ) (hq : ∀ p,0<q p) (I J : Finset P) (x : Fin 2→ℕ) :
    ∏ p : P, (positionChoices q (fun _ => univ) (twoColumns I J) x p).card =
      if sameOnShared q I J x then ∏ p ∈ univ \ (I∪J),q p else 0 := by
  classical
  by_cases hx : sameOnShared q I J x
  · rw [ite_eq_left hx]
    calc
      _ = ∏ p : P, if p∈I∪J then 1 else q p := by
        apply prod_congr rfl
        intro p _
        by_cases hpI : p∈I
        · have hu : p∈I∪J := mem_union_left _ hpI
          rw [used_choices_card _ _ _ _ _ ⟨0,by simpa [twoColumns] using hpI⟩,ite_eq_left hu]
          apply ite_eq_left
          refine ⟨⟨x 0%q p,Nat.mod_lt _ (hq p)⟩,mem_univ _,?_⟩
          intro j hj
          fin_cases j
          · rfl
          · have hpJ : p∈J := by simpa [twoColumns] using hj
            exact (hx p (mem_inter.mpr ⟨hpI,hpJ⟩)).symm
        · by_cases hpJ : p∈J
          · have hu : p∈I∪J := mem_union_right _ hpJ
            rw [used_choices_card _ _ _ _ _ ⟨1,by simpa [twoColumns] using hpJ⟩,ite_eq_left hu]
            apply ite_eq_left
            refine ⟨⟨x 1%q p,Nat.mod_lt _ (hq p)⟩,mem_univ _,?_⟩
            intro j hj
            fin_cases j
            · exact (hpI (by simpa [twoColumns] using hj)).elim
            · rfl
          · have hu : p∉I∪J := by simp [hpI,hpJ]
            rw [unused_choices _ _ _ _ _ (fun j => by fin_cases j <;> simp [twoColumns,hpI,hpJ]),ite_eq_right hu,card_univ,Fintype.card_fin]
      _ = ∏ p : P, if p∉I∪J then q p else 1 := by
        apply prod_congr rfl
        intro p _
        by_cases hp : p∈I∪J <;> simp [hp]
      _ = ∏ p ∈ univ.filter (fun p => p∉I∪J),q p := (prod_filter _ _).symm
      _ = _ := by congr 1; ext p; simp
  · rw [ite_eq_right hx]
    unfold sameOnShared at hx
    push Not at hx
    obtain ⟨p,hp,hn⟩ := hx
    apply prod_eq_zero (mem_univ p)
    rw [used_choices_card _ _ _ _ _ ⟨0,by simpa [twoColumns] using (mem_inter.mp hp).1⟩]
    apply ite_eq_right
    rintro ⟨a,_,ha⟩
    exact hn ((ha 0 (by simpa [twoColumns] using (mem_inter.mp hp).1)).trans
      (ha 1 (by simpa [twoColumns] using (mem_inter.mp hp).2)).symm)

/-- Exact raw second moment, accounting for the shared moduli without
any false assumption that the two columns are independent. -/
theorem pair_column_raw (S : Finset ℕ) (q : P→ℕ) (hq : ∀ p,0<q p) (I J : Finset P) :
    ∑ ω ∈ assignments q, (hitPositions S q I ω).card * (hitPositions S q J ω).card =
      (compatiblePairs S q I J).card * ∏ p ∈ univ \ (I∪J), q p := by
  classical
  have hh := joint_raw_moment 2 S q (fun _ => univ) (twoColumns I J)
  change ∑ ω ∈ Fintype.piFinset (fun _ => univ), (hitPositions S q I ω).card * (hitPositions S q J ω).card = _
  calc
    _ = ∑ ω ∈ Fintype.piFinset (fun _ => univ), ∏ j : Fin 2, (hitPositions S q (twoColumns I J j) ω).card := by
      apply sum_congr rfl
      intro ω _
      simp [Fin.prod_univ_two,twoColumns]
    _ = _ := by rw [hh]; simp only [pair_choices_product q hq]; rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl

/-- Exact normalized two-column moment, with the product over union of
selected moduli and actual compatible ordered position pairs. -/
theorem pair_column_expectation (S : Finset ℕ) (q : P→ℕ) (hq : ∀ p,0<q p) (I J : Finset P) :
    (∑ ω ∈ assignments q, ((hitPositions S q I ω).card:ℝ)*((hitPositions S q J ω).card:ℝ))/((assignments q).card:ℝ) =
      ((compatiblePairs S q I J).card:ℝ)/(∏ p ∈ I∪J, (q p:ℝ)) := by
  have H := congrArg (fun n : ℕ => (n:ℝ)) (pair_column_raw S q hq I J)
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_prod] at H
  rw [H,assignments,Fintype.card_piFinset]
  simp only [card_univ,Fintype.card_fin,Nat.cast_prod]
  have eq : (∏ p ∈ univ \ (I∪J), (q p:ℝ)) * (∏ p ∈ I∪J, (q p:ℝ)) = ∏ p : P, (q p:ℝ) :=
    prod_sdiff (subset_univ _)
  rw [← eq]
  have hp : (∏ p ∈ univ \ (I∪J), (q p:ℝ)) ≠ 0 := (prod_pos (fun p _ => by exact_mod_cast hq p)).ne'
  have hu : (∏ p ∈ I∪J, (q p:ℝ)) ≠ 0 := (prod_pos (fun p _ => by exact_mod_cast hq p)).ne'
  field_simp
end
end JacobsthalQueue.ColumnPairMoment



