import ConditionedColumn160
import DotJac20261227.Eq232ActualH

/-! Source (1944), one actual tested column after any chosen old residues,
including the additional fixed congruence j=b mod t. -/
open Finset
open scoped BigOperators
namespace DotJac20261227.Eq1944Column
noncomputable section
open JacobsthalQueue.ColumnJointMoments JacobsthalQueue.ConditionedColumn
open DotJac20261227.Eq232ActualH
variable {P : Type*} [Fintype P] [DecidableEq P]

omit [Fintype P] in
theorem coprime_extra_modEq (B : Finset P) (q : P→ℕ) (t : ℕ)
    (hc : ∀ p∈B,∀ r∈B,p≠r→(q p).Coprime (q r))
    (ht : ∀ p∈B,t.Coprime (q p)) {a b : ℕ}
    (h : ∀ p∈B,a%q p=b%q p) (he : a%t=b%t) :
      a%(t*∏p∈B,q p)=b%(t*∏p∈B,q p) :=
  (Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_prod_right_iff.mpr ht)).mp
    ⟨he,modEq_product B q hc h⟩

theorem fixed_row_count (J t b : ℕ) (q : P→ℕ) (B : Finset P)
    (fixed : ∀p,Fin (q p))
    (hc : ∀ p∈B,∀ r∈B,p≠r→(q p).Coprime (q r))
    (ht : ∀ p∈B,t.Coprime (q p)) :
    (hitPositions (testedPositions J t b) q B fixed).card ≤
      J/(t*∏p∈B,q p)+1 := by
  let d:= t*∏p∈B,q p
  rw [← card_range (J/d+1)]
  apply card_le_card_of_injOn (fun a : ℕ => a/d)
  · intro a ha
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp (mem_filter.mp (mem_filter.mp ha).1).1).le))
  · intro a ha z hz he
    have hh : a%d=z%d := coprime_extra_modEq B q t hc ht
      (fun p hp => ((mem_filter.mp ha).2 p hp).trans ((mem_filter.mp hz).2 p hp).symm)
      (((mem_filter.mp (mem_filter.mp ha).1).2).trans (mem_filter.mp (mem_filter.mp hz).1).2.symm)
    have h1 := Nat.mod_add_div a d
    have h2 := Nat.mod_add_div z d
    change a/d=z/d at he
    rw [hh,he] at h1
    omega

theorem actual_fixed_expectation (J t b : ℕ) (q : P→ℕ) (hq : ∀p,0<q p)
    (I U : Finset P) (fixed : ∀p,Fin (q p)) (h_t : 0<t)
    (hc : ∀ p∈I∩U,∀ r∈I∩U,p≠r→(q p).Coprime (q r))
    (ht : ∀ p∈I∩U,t.Coprime (q p)) :
    (∑ω∈Fintype.piFinset (allowed U fixed), ((hitPositions (testedPositions J t b) q I ω).card:ℝ))/
      ((Fintype.piFinset (allowed U fixed)).card:ℝ) ≤
    (((J:ℝ)/((t:ℝ)*∏p∈I∩U,(q p:ℝ)))+1)/(∏p∈I\U,(q p:ℝ)) := by
  rw [conditional_column_expectation _ q hq I U fixed]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hn := fixed_row_count J t b q (I∩U) fixed hc ht
  have hd : 0<t*∏p∈I∩U,q p := Nat.mul_pos h_t (Finset.prod_pos (fun p _ => hq p))
  have hle : ((J/(t*∏p∈I∩U,q p):ℕ):ℝ)≤(J:ℝ)/((t:ℝ)*∏p∈I∩U,(q p:ℝ)) := by
    apply (le_div_iff₀ (mul_pos (by exact_mod_cast h_t) (prod_pos (fun p _=>by exact_mod_cast hq p)))).mpr
    exact_mod_cast Nat.div_mul_le_self J (t*∏p∈I∩U,q p)
  have hn' : ((hitPositions (testedPositions J t b) q (I∩U) fixed).card:ℝ)≤
    ((J/(t*∏p∈I∩U,q p):ℕ):ℝ)+1 := by exact_mod_cast hn
  linarith

/-- The literal weighted term (1934) has (1944)'s algebraic bound, with
only the real numeric premises from (1918),(1921). q_p and t are the
arithmetic moduli; the residual τ product is over previously unseen primes. -/
theorem actual_fixed_weighted (J t b : ℕ) (q : P→ℕ) (hq : ∀p,0<q p)
    (I U : Finset P) (fixed : ∀p,Fin (q p)) (h_t : 0<t)
    (hc : ∀ p∈I∩U,∀ r∈I∩U,p≠r→(q p).Coprime (q r))
    (ht : ∀ p∈I∩U,t.Coprime (q p))
    (Δ : P→ℝ) (Δt a a0 tail : ℝ) (_ha : 0≤a) (ha0 : 0≤a0) (hΔ : ∀p∈I,0≤Δ p) (htΔ : 0≤Δt)
    (h1 : Δt/t ≤ a0) (h2 : ∀p∈I∩U,Δ p/(q p:ℝ)≤a)
    (h3 : Δt*(∏p∈I∩U,Δ p) ≤ (J:ℝ)*tail) :
    (Δt*(∏p∈I,Δ p))*
    ((∑ω∈Fintype.piFinset (allowed U fixed), ((hitPositions (testedPositions J t b) q I ω).card:ℝ))/
      ((Fintype.piFinset (allowed U fixed)).card:ℝ)) ≤
    (J:ℝ)*(a0*a^((I∩U).card)+tail)*(∏p∈I\U, Δ p/(q p:ℝ)) := by
  classical
  let B:=I∩U
  let C:=I\U
  have hI : C∪B=I := by
    ext p
    simp [C,B]
    tauto
  have hdis : Disjoint C B := by
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    exact (mem_sdiff.mp hp).2 (mem_inter.mp hp').2
  have hn : ∀p∈C,0≤Δ p/(q p:ℝ) :=
    fun p hp => div_nonneg (hΔ p (mem_sdiff.mp hp).1) (Nat.cast_nonneg _)
  have hC := prod_nonneg hn
  have htq : 0<(t:ℝ) := by exact_mod_cast h_t
  have hBq : 0<∏p∈B,(q p:ℝ) := prod_pos (fun p _ => by exact_mod_cast hq p)
  have hCq : 0<∏p∈C,(q p:ℝ) := prod_pos (fun p _ => by exact_mod_cast hq p)
  have hb1 : ∏p∈B,Δ p/(q p:ℝ) ≤ a^B.card := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun p hp => div_nonneg (hΔ p (mem_inter.mp hp).1) (Nat.cast_nonneg _)) h2
  have hbound : (Δt/t)*(∏p∈B,Δ p/(q p:ℝ)) ≤ a0*a^B.card := by
    exact mul_le_mul h1 hb1
      (prod_nonneg (fun p hp => div_nonneg (hΔ p (mem_inter.mp hp).1) (Nat.cast_nonneg _))) ha0
  calc
    _ ≤ (Δt*(∏p∈I,Δ p))*((((J:ℝ)/((t:ℝ)*∏p∈B,(q p:ℝ)))+1)/(∏p∈C,(q p:ℝ))) :=
      mul_le_mul_of_nonneg_left (actual_fixed_expectation J t b q hq I U fixed h_t hc ht)
        (mul_nonneg htΔ (prod_nonneg hΔ))
    _ = ((J:ℝ)*((Δt/t)*(∏p∈B,Δ p/(q p:ℝ)))+Δt*(∏p∈B,Δ p))*(∏p∈C,Δ p/(q p:ℝ)) := by
      have hpI : ∏p∈I,Δ p = (∏p∈C,Δ p)*(∏p∈B,Δ p) := by rw [← hI,prod_union hdis]
      rw [hpI,prod_div_distrib,prod_div_distrib]
      field_simp
    _ ≤ ((J:ℝ)*(a0*a^B.card)+(J:ℝ)*tail)*(∏p∈C,Δ p/(q p:ℝ)) :=
       mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)) h3) hC
    _ = _ := by ring

end
end DotJac20261227.Eq1944Column
#print axioms DotJac20261227.Eq1944Column.fixed_row_count
#print axioms DotJac20261227.Eq1944Column.actual_fixed_expectation
#print axioms DotJac20261227.Eq1944Column.actual_fixed_weighted