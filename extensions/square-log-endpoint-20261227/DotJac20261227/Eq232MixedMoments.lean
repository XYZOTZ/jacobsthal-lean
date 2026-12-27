import ColumnExpectation160
import ConditionedColumn160

/-! Exact mixed moments in the actual independent-residue experiment of §175:
the presieved set is *random*, shared by all rows, and all large-column
overlaps are retained. No asymptotic moment estimate is assumed or claimed. -/
open Finset
open scoped BigOperators
namespace DotJac20261227.Eq232MixedMoments
noncomputable section
open JacobsthalQueue.ResidueMoments JacobsthalQueue.ColumnJointMoments
open JacobsthalQueue.ColumnExpectation
variable {U P : Type*} [Fintype U] [DecidableEq U] [Fintype P] [DecidableEq P]

theorem mixed_raw (m : ℕ) (S : Finset ℕ) (r : U → ℕ) (q : P → ℕ)
    (A : ∀ p, Finset (Fin (q p))) (I : Fin m → Finset P) :
    ∑ σ : (∀ t, Fin (r t)), ∑ ω ∈ Fintype.piFinset A,
       ∏ j, (hitPositions (survivors S r σ) q (I j) ω).card =
    ∑ x ∈ Fintype.piFinset (fun _ : Fin m => S),
      (∏ t, (r t - (hits r x t).card)) * ∏ p, (positionChoices q A I x p).card := by
  classical
  let T := Fintype.piFinset (fun _ : Fin m => S)
  let g (x : Fin m → ℕ) := ∏ p, (positionChoices q A I x p).card
  have sub (σ : ∀ t, Fin (r t)) :
      Fintype.piFinset (fun _ : Fin m => survivors S r σ) =
      T.filter (fun x => σ ∈ choices r x) := by
    ext x
    simp only [T,Fintype.mem_piFinset,survivors,mem_filter,mem_choices]
    constructor
    · exact fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩
    · exact fun h j => ⟨h.1 j,h.2 j⟩
  simp_rw [joint_raw_moment,sub,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  change (∑ σ : (∀ t, Fin (r t)), if σ ∈ choices r x then g x else 0) = _ * g x
  rw [← Finset.sum_filter]
  simp [card_choices]

omit [Fintype U] [DecidableEq U] in
theorem single_hit_card (r : U → ℕ) (hr : ∀ t, 0 < r t) (x : Fin 1 → ℕ) (t : U) :
    (hits r x t).card = 1 := by
  classical
  have heq : hits r x t = {⟨x 0 % r t,Nat.mod_lt _ (hr t)⟩} := by
    ext z
    simp only [hits,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · rintro ⟨j,hj⟩
      have hj' : j = 0 := Subsingleton.elim _ _
      subst j
      exact Fin.ext hj.symm
    · rintro rfl
      exact ⟨0,rfl⟩
  simp [heq]

theorem survivors_sum (S : Finset ℕ) (r : U → ℕ) (hr : ∀ t, 0 < r t) :
    ∑ σ : (∀ t, Fin (r t)), (survivors S r σ).card =
      S.card * ∏ t, (r t - 1) := by
  have h := raw_moment 1 S r
  simpa [single_hit_card r hr,Fintype.card_piFinset_const] using h

theorem single_mixed_raw (S : Finset ℕ) (r : U → ℕ) (hr : ∀ t, 0 < r t)
    (q : P→ℕ) (hq : ∀ p, 0 < q p) (I : Finset P) :
    ∑ σ : (∀ t, Fin (r t)), ∑ ω ∈ assignments q,
      (hitPositions (survivors S r σ) q I ω).card =
    (S.card * ∏ t, (r t-1)) * ∏ p ∈ univ \ I, q p := by
  simp_rw [single_column_raw _ q hq I]
  rw [← Finset.sum_mul,survivors_sum S r hr]

/-- Exact first identity in (1939), with M the unconditional expected
presieved count, not a realised survivor count. -/
theorem weighted_mixed_mean {C : Type*} [DecidableEq C] (G : Finset C)
    (S : Finset ℕ) (r : U → ℕ) (hr : ∀ t, 0 < r t)
    (q : P→ℕ) (hq : ∀ p, 0 < q p) (I : C → Finset P) (d : C → ℝ) :
    (∑ σ : (∀ t, Fin (r t)), ∑ ω ∈ assignments q, ∑ i ∈ G,
       d i * ((hitPositions (survivors S r σ) q (I i) ω).card:ℝ)) /
      ((∏ t, (r t:ℝ)) * ∏ p, (q p:ℝ)) =
    ((S.card:ℝ) * ∏ t, (((r t - 1 : ℕ):ℝ)/(r t:ℝ))) *
      ∑ i ∈ G, d i / ∏ p ∈ I i, (q p:ℝ) := by
  classical
  let z (σ : ∀ t, Fin (r t)) (ω : ∀ p, Fin (q p)) (i : C) :=
    ((hitPositions (survivors S r σ) q (I i) ω).card:ℝ)
  have rearr :
      (∑ σ : (∀ t, Fin (r t)), ∑ ω ∈ assignments q, ∑ i ∈ G, d i * z σ ω i) =
      ∑ i ∈ G, d i * (∑ σ : (∀ t, Fin (r t)), ∑ ω ∈ assignments q, z σ ω i) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := G) (t := univ)]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.sum_comm]
  change (_ : ℝ) / _ = _
  change (∑ σ : (∀ t, Fin (r t)), ∑ ω ∈ assignments q, ∑ i ∈ G, d i * z σ ω i) / _ = _
  rw [rearr,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := congrArg Nat.cast (α := ℕ) (β := ℝ) (single_mixed_raw S r hr q hq (I i))
  push_cast at h
  change (∑ σ : (∀ t, Fin (r t)), ∑ ω ∈ assignments q, z σ ω i) = _ at h
  rw [h,Finset.prod_div_distrib]
  have ht := Finset.prod_sdiff (f := fun p : P => (q p : ℝ)) (Finset.subset_univ (I i))
  have h1 : (∏ p ∈ univ \ I i, (q p : ℝ)) ≠ 0 :=
    (prod_pos (fun p _ => by exact_mod_cast hq p)).ne'
  have h2 : (∏ p ∈ I i, (q p : ℝ)) ≠ 0 :=
    (prod_pos (fun p _ => by exact_mod_cast hq p)).ne'
  have h3 : (∏ t, (r t : ℝ)) ≠ 0 := (prod_pos (fun t _ => by exact_mod_cast hr t)).ne'
  rw [← ht]
  field_simp

end
end DotJac20261227.Eq232MixedMoments
#print axioms DotJac20261227.Eq232MixedMoments.mixed_raw
#print axioms DotJac20261227.Eq232MixedMoments.survivors_sum
#print axioms DotJac20261227.Eq232MixedMoments.single_mixed_raw
#print axioms DotJac20261227.Eq232MixedMoments.weighted_mixed_mean