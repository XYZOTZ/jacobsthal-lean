import DotJac20261227.Eq1946CentralSource
import DotJac20261227.Eq1962ActualResidues
import DotJac20261227.Eq1939Covariance

open Finset
open scoped BigOperators
namespace DotJac20261227.Eq1946UniformClass
noncomputable section
open DotJac20261227.Eq1946RelativeMoments DotJac20261227.Eq1946ActualRelative DotJac20261227.Eq1946CentralSource
open DotJac20261227.Eq1939SourceVariance DotJac20261227.Eq1962ActualResidues DotJac20261227.Eq1939Covariance
open JacobsthalQueue.ResidueMoments JacobsthalQueue.ColumnJointMoments JacobsthalQueue.ColumnExpectation JacobsthalQueue.ConditionedColumn
set_option maxHeartbeats 5000000
variable {P : Type*} [Fintype P] [LinearOrder P]

def smallForbidden (X : Finset ℕ) (t : ℕ) (ht : 0<t) : Finset (Fin t) :=
  X.image (fun j=>⟨j%t,Nat.mod_lt j ht⟩)

theorem forbidden_card (X : Finset ℕ) (t : ℕ) (ht : 0<t) :
    (smallForbidden X t ht).card = (X.image (fun j=>j%t)).card := by
  rw [←card_image_of_injective (smallForbidden X t ht) Fin.val_injective]
  congr 1
  rw [smallForbidden,image_image]
  rfl

def smallChoices (A X : Finset ℕ) (hA : ∀t∈A,t.Prime) : Finset (Eq1939SourceVariance.Small A) :=
  Fintype.piFinset (fun t=>univ\smallForbidden X t.val (hA t.val t.property).pos)

theorem smallChoices_card (A X : Finset ℕ) (hA : ∀t∈A,t.Prime) :
    (smallChoices A X hA).card=∏t : {t // t∈A},(t.val-(X.image (fun j=>j%t.val)).card) := by
  rw [smallChoices,Fintype.card_piFinset]
  apply prod_congr rfl
  intro t _
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,forbidden_card]

/-- The actual independent model reference probability for the genuine
class event. Unlike an independence assumption between W/H rows, this
is an exact single-coordinate factor product, with repeated forbidden
residues counted once. -/
theorem model_reference (J : ℕ) (A X : Finset ℕ) (hA : ∀t∈A,t.Prime) (hX : X⊆range J)
    (q : P→ℕ) (hq : ∀p,0<q p) (C : Finset P) (fix : ∀p,Fin (q p)) :
    massEvent (pop A q) (uniform A q) (classEvent J A q X C fix) =
      (∏t∈A,(1-((X.image (fun j=>j%t)).card:ℝ)/t))*(∏p∈C,(q p:ℝ)⁻¹) := by
  classical
  let Q := Fintype.piFinset (allowed C fix)
  let U := smallChoices A X hA
  have hsmall (σ : Eq1939SourceVariance.Small A) : σ∈U ↔ ∀j∈X,j∈survivorCount J A σ := by
    simp only [U,smallChoices,Fintype.mem_piFinset,mem_sdiff,mem_univ,true_and]
    constructor
    · intro h j hj
      apply mem_filter.mpr
      refine ⟨hX hj,?_⟩
      intro t he
      apply h t
      exact mem_image.mpr ⟨j,hj,Fin.ext he⟩
    · intro h t ht
      obtain ⟨j,hj,he⟩:=mem_image.mp ht
      exact (mem_filter.mp (h j hj)).2 t (congrArg Fin.val he)
  have hlarge (ω : ∀p,Fin (q p)) : ω∈Q ↔ ∀p∈C,ω p=fix p := by
    simp only [Q,Fintype.mem_piFinset,allowed]
    constructor
    · intro h p hp
      simpa [hp] using h p
    · intro h p
      by_cases hp:p∈C
      · simp [hp,h p hp]
      · simp [hp]
  have he : (pop A q).filter (classEvent J A q X C fix)=U ×ˢ Q := by
    ext ω
    simp only [mem_filter,mem_product,hsmall,hlarge,classEvent]
    constructor
    · exact fun h=>h.2
    · intro h
      refine ⟨?_ ,h⟩
      simp [pop,assignments]
  unfold massEvent
  rw [uniform_integral,←sum_filter,he,sum_const,nsmul_eq_mul,mul_one,card_product,pop_card,smallChoices_card,allowed_size]
  unfold T0 T1
  push_cast
  rw [prod_attach A (fun t=>1-((X.image (fun j=>j%t)).card:ℝ)/t) |> Eq.symm]
  rw [mul_div_mul_comm,←prod_div_distrib]
  have hs : ∏t : {t //t∈A},((↑(t.val-(X.image (fun j=>j%t.val)).card):ℝ)/(t.val:ℝ)) =
      ∏t : {t //t∈A},(1-((X.image (fun j=>j%t.val)).card:ℝ)/t.val) := by
    apply prod_congr rfl
    intro t _
    have hc : (X.image (fun j=>j%t.val)).card≤t.val := by
      calc
        _ ≤ (range t.val).card := by
          apply card_le_card
          intro x hx
          obtain ⟨j,_,rfl⟩:=mem_image.mp hx
          exact mem_range.mpr (Nat.mod_lt j (hA t.val t.property).pos)
        _ = _ := card_range _
    rw [Nat.cast_sub hc]
    have ht : (t.val:ℝ)≠0 := by exact_mod_cast (hA t.val t.property).ne_zero
    field_simp
  rw [hs]
  have hq1 : (∏p∈C,(q p:ℝ))≠0 := (prod_pos (fun p _=>by exact_mod_cast hq p)).ne'
  have hq2 : (∏p∈univ\C,(q p:ℝ))≠0 := (prod_pos (fun p _=>by exact_mod_cast hq p)).ne'
  have hc := prod_sdiff (f:=fun p=>(q p:ℝ)) (subset_univ C)
  rw [←hc,prod_inv_distrib]
  field_simp
  simp

/-- Natural residue image is exactly the ZMod residue image of the same
integer positions, ready for direct comparison with SmallUnified. -/
theorem actual_density_card (X : Finset ℕ) (t : ℕ) (ht : 0<t) :
    (X.image (fun j=>j%t)).card = ((X.image (fun j : ℕ => (j : ℤ))).image (fun j : ℤ => (j : ZMod t))).card := by
  let _ : NeZero t := ⟨ht.ne'⟩
  rw [←card_image_of_injective _ (ZMod.val_injective t),image_image,image_image]
  congr 1
  apply image_congr
  intro j _
  simp [Function.comp_def,ZMod.val_natCast]

end
end DotJac20261227.Eq1946UniformClass
#print axioms DotJac20261227.Eq1946UniformClass.model_reference
#print axioms DotJac20261227.Eq1946UniformClass.actual_density_card