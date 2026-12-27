import DotJac20261227.Eq1944Integrated
import DotJac20261227.Eq1939LargeOverlap

open Finset
open scoped BigOperators
namespace DotJac20261227.Eq1942Rows
noncomputable section
open JacobsthalQueue.ColumnJointMoments JacobsthalQueue.ConditionedColumn
open DotJac20261227.Eq175PatternSum DotJac20261227.Eq175Overlap
open DotJac20261227.Eq175ChooseBudget DotJac20261227.Eq1944Integrated
variable {P : Type*} [Fintype P] [LinearOrder P]

/-- Per-column conditional contribution in (1942), from real CRT counting
of a fixed overlap in any actual presieved S⊆[0,J). Penalties charge the
whole common-set density and the true ceiling on its product Δ. -/
theorem large_row (S : Finset ℕ) (J : ℕ) (hS : ∀j∈S,j≤J)
    (q : P→ℕ) (hq : ∀p,0<q p) (I U : Finset P) (fixed : ∀p,Fin (q p))
    (hc : ∀p∈I∩U,∀r∈I∩U,p≠r→(q p).Coprime (q r))
    (Δ : P→ℝ) (hΔ : ∀p,0≤Δ p) (a0 tail : ℝ)
    (h1 : (∏p∈I∩U,Δ p/(q p:ℝ))≤a0) (h2 : (∏p∈I∩U,Δ p)≤(J:ℝ)*tail) :
    (∏p∈I,Δ p)*
      ((∑ω∈Fintype.piFinset (allowed U fixed),((hitPositions S q I ω).card:ℝ))/
       ((Fintype.piFinset (allowed U fixed)).card:ℝ)) ≤
      (J:ℝ)*(a0+tail)*(∏p∈I\U,Δ p/(q p:ℝ)) := by
  classical
  let B:=I∩U
  let C:=I\U
  have hBC : C∪B=I := by ext p; simp [B,C];tauto
  have hd : Disjoint C B := by
    apply disjoint_left.mpr
    intro p hp hpb
    exact (mem_sdiff.mp hp).2 (mem_inter.mp hpb).2
  have hprod : ∏p∈I,Δ p = (∏p∈C,Δ p)*(∏p∈B,Δ p) := by rw [←hBC,prod_union hd]
  have hbq : 0<∏p∈B,(q p:ℝ) := prod_pos (fun p _=>by exact_mod_cast hq p)
  have hcq : 0<∏p∈C,(q p:ℝ) := prod_pos (fun p _=>by exact_mod_cast hq p)
  have hfloor : ((J/(∏p∈B,q p):ℕ):ℝ) ≤ (J:ℝ)/(∏p∈B,(q p:ℝ)) := by
    apply (le_div_iff₀ hbq).mpr
    exact_mod_cast Nat.div_mul_le_self J (∏p∈B,q p)
  have hmain := conditional_column_bound S J hS q hq I U fixed hc
  change _ ≤ (((J/(∏p∈B,q p)+1:ℕ):ℝ))/(∏p∈C,(q p:ℝ)) at hmain
  have hsum : ((J/(∏p∈B,q p)+1:ℕ):ℝ)≤(J:ℝ)/(∏p∈B,(q p:ℝ))+1 := by push_cast;linarith
  have hmain' := hmain.trans (div_le_div_of_nonneg_right hsum hcq.le)
  have hC : 0≤∏p∈C,Δ p/(q p:ℝ) := prod_nonneg (fun p _=>div_nonneg (hΔ p) (Nat.cast_nonneg _))
  calc
    _ ≤ (∏p∈I,Δ p)*(((J:ℝ)/(∏p∈B,(q p:ℝ))+1)/(∏p∈C,(q p:ℝ))) :=
      mul_le_mul_of_nonneg_left hmain' (prod_nonneg (fun p _=>hΔ p))
    _ = ((J:ℝ)*(∏p∈B,Δ p/(q p:ℝ))+(∏p∈B,Δ p))*(∏p∈C,Δ p/(q p:ℝ)) := by
      rw [hprod,prod_div_distrib,prod_div_distrib]
      field_simp
    _ ≤ ((J:ℝ)*a0+(J:ℝ)*tail)*(∏p∈C,Δ p/(q p:ℝ)) :=
      mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2) hC
    _ = _ := by ring

omit [Fintype P] in
/-- Summing over the literal overlap partition bounds the actual unseen
weights. Even when all remaining column coordinates are counted, the
combinatorial multiplicity is the finite binomial sum, not a free parameter. -/
theorem unseen_sum {m:ℕ} (F : Finset (Fin m→P)) (U : Finset P) (τ : P→ℝ)
    (hF : ∀f∈F,StrictMono f) (W : ℝ)
    (hproj : ∀ j B T,B∈U.powersetCard j → T∈(Finset.univ : Finset (Fin m)).powersetCard j →
      ∑r∈(fibre F U B T).image (projectFree T),∏i,τ (r i)≤W) :
    (∑f∈F,∏p∈col f\U,τ p) ≤
      W*(∑j∈range (m+1),(Nat.choose U.card j:ℝ)*(Nat.choose m j:ℝ)) := by
  classical
  let wt:=fun f : Fin m→P => ∏i : {i // i∉oldSlots U f},τ (f i.1)
  have hm : ∀f∈F,(oldSlots U f).card∈range (m+1) := by
    intro f _
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (by simpa using card_le_card (subset_univ (oldSlots U f)))
  calc
    _ = ∑f∈F,wt f := sum_congr rfl (fun f hf=>unused_prod_eq U f (hF f hf) τ)
    _ = ∑j∈range (m+1),∑f∈F.filter (fun f=>(oldSlots U f).card=j),wt f :=
      (sum_fiberwise_of_maps_to hm _).symm
    _ ≤ ∑j∈range (m+1),(Nat.choose U.card j:ℝ)*(Nat.choose m j:ℝ)*W :=
      sum_le_sum (fun j _=>by simpa [wt] using overlap_bound F U j τ W hF (fun B T hB hT=>hproj j B T hB hT))
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring

/-- Actual high-overlap conditional sum of source (1942). The only inputs
are the retained-column density/Δ ceilings, real geometric support and true
projected-layer weights. Each count is on S, not a mean-field surrogate. -/
theorem conditional_large_rows {m:ℕ} (S : Finset ℕ) (J : ℕ) (hS : ∀j∈S,j≤J)
    (F : Finset (Fin m→P)) (U : Finset P) (q : P→ℕ) (hq : ∀p,0<q p)
    (hc : ∀p r : P,p≠r→(q p).Coprime (q r))
    (hF : ∀f∈F,StrictMono f) (Δ : P→ℝ) (hΔ : ∀p,0≤Δ p)
    (a0 tail W : ℝ) (ha : 0≤a0+tail) (hU : U.card ≤ m)
    (h1 : ∀f∈F,(∏p∈col f∩U,Δ p/(q p:ℝ))≤a0)
    (h2 : ∀f∈F,(∏p∈col f∩U,Δ p)≤(J:ℝ)*tail)
    (hW : 0≤W)
    (hproj : ∀ j B T,B∈U.powersetCard j → T∈(Finset.univ : Finset (Fin m)).powersetCard j →
      ∑r∈(fibre F U B T).image (projectFree T),∏i,Δ (r i)/(q (r i):ℝ)≤W)
    (fixed : ∀p,Fin (q p)) :
    let Q:=Fintype.piFinset (allowed U fixed)
    (∑ω∈Q,∑f∈F,(∏p∈col f,Δ p)*((hitPositions S q (col f) ω).card:ℝ))/(Q.card:ℝ) ≤
      (J:ℝ)*(a0+tail)*W*(Real.exp (m:ℝ)*(2:ℝ)^m) := by
  classical
  dsimp only
  let Q:=Fintype.piFinset (allowed U fixed)
  let τ:=fun p=>Δ p/(q p:ℝ)
  have hmain :
      (∑ω∈Q,∑f∈F,(∏p∈col f,Δ p)*((hitPositions S q (col f) ω).card:ℝ))/(Q.card:ℝ) ≤
      (J:ℝ)*(a0+tail)*(∑f∈F,∏p∈col f\U,τ p) := by
    rw [sum_comm]
    simp_rw [←mul_sum,sum_div,mul_div_assoc]
    rw [mul_sum]
    apply sum_le_sum
    intro f hf
    exact large_row S J hS q hq (col f) U fixed (fun p _ r _ hpr=>hc p r hpr)
      Δ hΔ a0 tail (h1 f hf) (h2 f hf)
  apply hmain.trans
  calc
    _ ≤ (J:ℝ)*(a0+tail)*(W*(∑j∈range (m+1),(Nat.choose U.card j:ℝ)*(Nat.choose m j:ℝ))) :=
      mul_le_mul_of_nonneg_left (unseen_sum F U τ hF W hproj) (mul_nonneg (Nat.cast_nonneg _) ha)
    _ ≤ (J:ℝ)*(a0+tail)*(W*(Real.exp (m:ℝ)*(2:ℝ)^m)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) ha)
      apply mul_le_mul_of_nonneg_left _ hW
      have h := unweighted_choose U.card m 1 (by simpa using hU)
      norm_num at h
      exact h
    _ = _ := by ring

end
end DotJac20261227.Eq1942Rows
#print axioms DotJac20261227.Eq1942Rows.large_row
#print axioms DotJac20261227.Eq1942Rows.unseen_sum
#print axioms DotJac20261227.Eq1942Rows.conditional_large_rows