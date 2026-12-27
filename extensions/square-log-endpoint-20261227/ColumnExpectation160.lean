import ColumnJointMoments160
import Mathlib
open Finset
open scoped BigOperators
namespace JacobsthalQueue.ColumnExpectation
noncomputable section
open ColumnJointMoments
variable {P : Type*} [Fintype P] [DecidableEq P]

def assignments (q : P→ℕ) : Finset (∀ p,Fin (q p)) := Fintype.piFinset (fun _ => univ)

/-- Actual one-column product count when all residue classes range freely. -/
theorem single_column_raw (S : Finset ℕ) (q : P→ℕ) (hq : ∀ p,0<q p) (I : Finset P) :
    ∑ ω ∈ assignments q, (hitPositions S q I ω).card = S.card * ∏ p ∈ univ \ I, q p := by
  classical
  have h := joint_raw_moment 1 S q (fun _ => univ) (fun _ => I)
  simp only [Fin.prod_univ_one] at h
  change ∑ ω ∈ Fintype.piFinset (fun _ => univ), (hitPositions S q I ω).card = _
  rw [h]
  have hterm (x : Fin 1→ℕ) (p : P) :
      (positionChoices q (fun _ => univ) (fun _ => I) x p).card = if p ∈ I then 1 else q p := by
    by_cases hp : p∈I
    · rw [used_choices_card _ _ _ _ _ ⟨0,hp⟩,ite_eq_left hp]
      apply ite_eq_left
      refine ⟨⟨x 0%q p,Nat.mod_lt _ (hq p)⟩,mem_univ _,?_⟩
      intro j _
      have hj : j=0 := Subsingleton.elim _ _
      subst j
      rfl
    · rw [unused_choices _ _ _ _ _ (fun _ => hp),ite_eq_right hp,card_univ,Fintype.card_fin]
  simp only [hterm]
  have hpi : ∏ p : P, (if p ∈ I then 1 else q p) = ∏ p ∈ univ \ I, q p := by
    calc
      _ = ∏ p : P, if p∉I then q p else 1 := by
        apply prod_congr rfl
        intro p _
        by_cases hp : p∈I <;> simp [hp]
      _ = ∏ p ∈ univ.filter (fun p => p∉I), q p := (Finset.prod_filter _ _).symm
      _ = _ := by congr 1; ext p; simp
  rw [hpi,sum_const,Fintype.card_piFinset_const,pow_one,nsmul_eq_mul]
  rfl

/-- Exact expectation (1778) of the actual hit count after fixing S.
The divisor is the product of actual selected column moduli. -/
theorem single_column_expectation (S : Finset ℕ) (q : P→ℕ) (hq : ∀ p,0<q p) (I : Finset P) :
    ((∑ ω ∈ assignments q, (hitPositions S q I ω).card):ℝ)/((assignments q).card:ℝ) =
      (S.card:ℝ)/(∏ p ∈ I, (q p:ℝ)) := by
  rw [← Nat.cast_sum,single_column_raw S q hq I,assignments,Fintype.card_piFinset]
  simp only [card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_prod]
  have eq : (∏ p ∈ univ \ I, (q p:ℝ)) * (∏ p ∈ I, (q p:ℝ)) = ∏ p : P, (q p:ℝ) :=
    Finset.prod_sdiff (Finset.subset_univ I)
  rw [← eq]
  have hp : (∏ p ∈ univ \ I, (q p:ℝ)) ≠ 0 := (prod_pos (fun p _ => by exact_mod_cast hq p)).ne'
  have hi : (∏ p ∈ I, (q p:ℝ)) ≠ 0 := (prod_pos (fun p _ => by exact_mod_cast hq p)).ne'
  field_simp

/-- Exact expectation of the weighted column variable Z_I = Δ_I m_I. -/
theorem weighted_column_expectation (S : Finset ℕ) (q : P→ℕ) (hq : ∀ p,0<q p) (I : Finset P) (Δ : ℝ) :
    (∑ ω ∈ assignments q, Δ * ((hitPositions S q I ω).card:ℝ))/((assignments q).card:ℝ) =
      (S.card:ℝ)*Δ/(∏ p ∈ I, (q p:ℝ)) := by
  rw [← mul_sum,mul_div_assoc]
  rw [single_column_expectation S q hq I,← mul_div_assoc,mul_comm Δ]
end
end JacobsthalQueue.ColumnExpectation


