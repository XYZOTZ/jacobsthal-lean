import DotJac20261227.Eq1944Column

open Finset
open scoped BigOperators
namespace DotJac20261227.Eq1943Deterministic
noncomputable section
open JacobsthalQueue.ColumnJointMoments
open DotJac20261227.Eq232ActualH DotJac20261227.Eq1944Column

variable {P C : Type*} [Fintype P] [DecidableEq P] [DecidableEq C]

omit [DecidableEq C] in
/-- A single actual (1934) observable at a deterministic residue assignment.
Both the principal count and the +1 rounding term are charged with their
true weights. The latter is bounded by the retained-column ceiling and
the exact number of selected columns, not by all possible columns. -/
theorem deterministic_bound (J t b : ℕ) (q : P→ℕ) (hq : ∀p,0<q p)
    (G : Finset C) (I : C→Finset P) (Δ : P→ℝ) (Δt rootTail a w M : ℝ)
    (h_t : 0<t) (hw : 2≤w) (hΔ : ∀p,0≤Δ p) (htΔ : 0≤Δt)
    (_ha : 0≤a) (ha1 : a≤1) (ht : Δt/t≤a)
    (hc : ∀i∈G,∀p∈I i,∀s∈I i,p≠s→(q p).Coprime (q s))
    (hct : ∀i∈G,∀p∈I i,t.Coprime (q p))
    (hs : ∑ i∈G,∏p∈I i,Δ p/(q p:ℝ) ≤ w^16)
    (hR : ∀i∈G,Δt*(∏p∈I i,Δ p) ≤ (J:ℝ)*rootTail)
    (hcount : (G.card:ℝ)*rootTail≤w^16)
    (hM : (J:ℝ)≤M*w)
    (ω : ∀p,Fin (q p)) :
    H J t b q G (I) (fun i=>∏p∈I i,Δ p) Δt ω ≤ M*w^25 := by
  classical
  have htq : 0<(t:ℝ) := by exact_mod_cast h_t
  have hM0 : 0≤M := by nlinarith only [hM,(show 0≤(J:ℝ) by positivity),(show 0<w by linarith)]
  have hper (i : C) (hi : i∈G) :
      (Δt*(∏p∈I i,Δ p))*((hitPositions (testedPositions J t b) q (I i) ω).card:ℝ) ≤
      (J:ℝ)*a*(∏p∈I i,Δ p/(q p:ℝ))+(J:ℝ)*rootTail := by
    have hn := fixed_row_count J t b q (I i) ω (hc i hi) (hct i hi)
    have hp : 0<∏p∈I i,(q p:ℝ) := prod_pos (fun p _ => by exact_mod_cast hq p)
    have hfloor : ((J/(t*∏p∈I i,q p):ℕ):ℝ)≤(J:ℝ)/((t:ℝ)*∏p∈I i,(q p:ℝ)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      exact_mod_cast Nat.div_mul_le_self J (t*∏p∈I i,q p)
    have hc' : ((hitPositions (testedPositions J t b) q (I i) ω).card:ℝ)≤
      ((J/(t*∏p∈I i,q p):ℕ):ℝ)+1 := by exact_mod_cast hn
    have hQ : 0≤∏p∈I i,Δ p/(q p:ℝ) := prod_nonneg (fun p _=>div_nonneg (hΔ p) (Nat.cast_nonneg _))
    calc
      _ ≤ (Δt*(∏p∈I i,Δ p))*((J:ℝ)/((t:ℝ)*∏p∈I i,(q p:ℝ))+1) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg htΔ (prod_nonneg (fun p _=>hΔ p)))
      _ = ((J:ℝ)*(Δt/t))*(∏p∈I i,Δ p/(q p:ℝ))+Δt*(∏p∈I i,Δ p) := by
        rw [prod_div_distrib]
        field_simp
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)) hQ) (hR i hi)
  have hmain : H J t b q G I (fun i=>∏p∈I i,Δ p) Δt ω ≤
    (J:ℝ)*a*(∑i∈G,∏p∈I i,Δ p/(q p:ℝ))+(J:ℝ)*(G.card:ℝ)*rootTail := by
    unfold H
    rw [mul_sum]
    calc
      _ ≤ ∑i∈G,((J:ℝ)*a*(∏p∈I i,Δ p/(q p:ℝ))+(J:ℝ)*rootTail) := by
        apply sum_le_sum
        intro i hi
        simpa only [mul_assoc] using hper i hi
      _ = _ := by rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul];ring
  have hj : 0≤(J:ℝ) := Nat.cast_nonneg _
  have hbound : (J:ℝ)*a*(∑i∈G,∏p∈I i,Δ p/(q p:ℝ))+(J:ℝ)*(G.card:ℝ)*rootTail ≤
    2*(J:ℝ)*w^16 := by
    rw [mul_assoc (J:ℝ) (G.card:ℝ) rootTail]
    have hh : a*(∑i∈G,∏p∈I i,Δ p/(q p:ℝ))≤w^16 := by
      have htarget := mul_le_mul ha1 hs (sum_nonneg (fun i hi=>prod_nonneg (fun p hp=>div_nonneg (hΔ p) (Nat.cast_nonneg _)))) zero_le_one
      simpa using htarget
    have h1:=mul_le_mul_of_nonneg_left hh hj
    have h2:=mul_le_mul_of_nonneg_left hcount hj
    nlinarith only [h1,h2]
  apply hmain.trans (hbound.trans _)
  calc
    _ ≤ 2*(M*w)*w^16 := by nlinarith [mul_le_mul_of_nonneg_right hM (show 0≤w^16 by positivity)]
    _ = M*(2*w^17) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hM0
      calc
        2*w^17 ≤ w*w^17 := mul_le_mul_of_nonneg_right hw (by positivity)
        _ = w^18 := by ring
        _ ≤ w^25 := pow_le_pow_right₀ (by linarith) (by decide)

end
end DotJac20261227.Eq1943Deterministic
#print axioms DotJac20261227.Eq1943Deterministic.deterministic_bound