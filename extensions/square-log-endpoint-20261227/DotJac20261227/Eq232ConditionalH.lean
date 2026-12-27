import DotJac20261227.Eq232ActualH

/-! Repeated conditioning for source (1945). Prefixes are actual intersections
of assignment constraints, not independent column draws. The only remaining
input is the bound at a single extension at every feasible prefixStates. -/
open Finset
open scoped BigOperators
namespace DotJac20261227.Eq232ConditionalH
noncomputable section
open JacobsthalQueue.ColumnJointMoments DotJac20261227.Eq232ActualH

def prefixStates {Ω L : Type*} (S : Finset Ω) (E : L→Ω→Prop) [∀ i ω, Decidable (E i ω)] :
    List L → Finset Ω
  | [] => S
  | i::l => (prefixStates S E l).filter (E i)

def val {Ω L : Type*} (F : Finset L) (E : L→Ω→Prop) [∀ i ω, Decidable (E i ω)]
    (c : L→ℝ) (ω : Ω) : ℝ := ∑i∈F, if E i ω then c i else 0

theorem chain {Ω L : Type*} (S : Finset Ω) (F : Finset L) (E : L→Ω→Prop)
    [∀ i ω, Decidable (E i ω)] (c : L→ℝ) (hc : ∀ i∈F, 0≤c i) (K : ℕ) (B : ℝ) (hB : 0≤B)
    (hstep : ∀ l : List L, l.length < K → (∀ i∈l,i∈F) →
      ∑ i∈F,c i*((prefixStates S E (i::l)).card:ℝ) ≤ B*((prefixStates S E l).card:ℝ)) :
    ∑ ω∈S, val F E c ω ^ K ≤ B^K*(S.card:ℝ) := by
  classical
  have peel (l : List L) (n : ℕ) :
      ∑ ω∈prefixStates S E l, val F E c ω^(n+1) =
      ∑ i∈F, c i * ∑ ω∈prefixStates S E (i::l), val F E c ω ^ n := by
    calc
      _ = ∑ ω∈prefixStates S E l, ∑ i∈F, if E i ω then c i*(val F E c ω)^n else 0 := by
        apply sum_congr rfl
        intro ω _
        rw [pow_succ,mul_comm]
        conv_lhs => lhs; unfold val
        rw [sum_mul]
        apply sum_congr rfl
        intro i _
        split_ifs <;> simp
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [prefixStates,Finset.sum_filter,Finset.mul_sum]
        apply sum_congr rfl
        intro ω _
        split_ifs <;> simp
  have induct (n : ℕ) : ∀ l : List L,n+l.length≤K → (∀ i∈l,i∈F) →
      (∑ ω∈prefixStates S E l, val F E c ω^n) ≤ B^n*((prefixStates S E l).card:ℝ) := by
    induction n with
    | zero => intro l _ _; simp
    | succ n ih =>
      intro l hl hL
      rw [peel]
      calc
        _ ≤ ∑i∈F, c i*(B^n*((prefixStates S E (i::l)).card:ℝ)) := by
          apply sum_le_sum
          intro i hi
          apply mul_le_mul_of_nonneg_left _ (hc i hi)
          apply ih
          · simp; omega
          · intro j hj
            rcases List.mem_cons.mp hj with rfl | hj
            · exact hi
            · exact hL j hj
        _ = B^n * ∑i∈F,c i*((prefixStates S E (i::l)).card:ℝ) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro i _
          ring
        _ ≤ B^n*(B*((prefixStates S E l).card:ℝ)) :=
          mul_le_mul_of_nonneg_left (hstep l (by omega) hL) (pow_nonneg hB _)
        _ = _ := by rw [pow_succ];ring
  simpa [prefixStates] using induct K [] (by simp) (by simp)

def matchRow {P C : Type*} [DecidableEq P] (q : P→ℕ) (I : C→Finset P)
    (i : C × ℕ) (ω : ∀p,Fin (q p)) : Prop :=
  ∀ p∈I i.1, i.2 % q p = (ω p).val

theorem H_eq_atoms {P C : Type*} [Fintype P] [DecidableEq P] [DecidableEq C]
    (J t b : ℕ) (q : P→ℕ) (G : Finset C) (I : C→Finset P) (d : C→ℝ)
    (e : ℝ) (ω : ∀p, Fin (q p)) :
    H J t b q G I d e ω =
    @val _ _ (G.product (testedPositions J t b)) (matchRow q I) (fun _i _ω => Classical.propDecidable _)
      (fun i => e*d i.1) ω := by
  classical
  unfold H val
  rw [Finset.product_eq_sprod,Finset.sum_product,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  let R := (testedPositions J t b).filter (fun j=>matchRow q I (i,j) ω)
  have hR : R = hitPositions (testedPositions J t b) q (I i) ω := by
    ext j
    simp [R,matchRow,hitPositions]
    exact @Finset.mem_filter ℕ (fun a=>matchRow q I (i,a) ω) (fun a=>Classical.propDecidable (matchRow q I (i,a) ω)) (testedPositions J t b) j
  rw [←hR]
  calc
    _ = ∑_j∈R,e*d i := by simp only [sum_const,nsmul_eq_mul];ring
    _ = _ := by
      unfold R
      rw [sum_filter]

/-- Actual H on the tested residue progression. Raising to k and iterating
conditioning is now proved, not a premise about a k-th raw moment. -/
theorem real_H_chain {P C : Type*} [Fintype P] [DecidableEq P] [DecidableEq C]
    (J t b K : ℕ) (q : P→ℕ) (A : ∀p,Finset (Fin (q p)))
    (G : Finset C) (I : C→Finset P) (d : C→ℝ) (e B : ℝ)
    (hd : ∀ i∈G,0≤d i) (he : 0≤e) (hB : 0≤B)
    (hstep : let S:= Fintype.piFinset A
             let F:=G.product (testedPositions J t b)
             let E:=matchRow q I
             let states := @prefixStates _ _ S E (fun _i _ω => Classical.propDecidable _)
             ∀ l : List (C×ℕ),l.length<K → (∀i∈l,i∈F) →
               ∑ i∈F,(e*d i.1)*((states (i::l)).card:ℝ) ≤ B*((states l).card:ℝ)) :
    ∑ ω∈Fintype.piFinset A, (H J t b q G I d e ω)^K ≤
       B^K*((Fintype.piFinset A).card:ℝ) := by
  classical
  simp_rw [H_eq_atoms]
  apply @chain _ _ (Fintype.piFinset A) (G.product (testedPositions J t b))
    (matchRow q I) (fun _i _ω => Classical.propDecidable _) (fun i => e*d i.1) _ K B hB hstep
  intro i hi
  exact mul_nonneg he (hd i.1 (mem_product.mp hi).1)

end
end DotJac20261227.Eq232ConditionalH
#print axioms DotJac20261227.Eq232ConditionalH.chain
#print axioms DotJac20261227.Eq232ConditionalH.H_eq_atoms
#print axioms DotJac20261227.Eq232ConditionalH.real_H_chain