import DotJac20261227.Eq175PatternSum

open Finset
open scoped BigOperators
namespace DotJac20261227.Eq175Overlap
noncomputable section
open DotJac20261227.Eq175PatternSum
variable {L P : Type*} [LinearOrder L] [LinearOrder P] [Fintype L]

/-- At exactly j shared primes the total unseen weight is bounded by
choose(|U|,j) choose(m,j) times the projected-column bound. The old-position
and old-prime choices here are literal sets arising from each actual column. -/
theorem overlap_bound (F : Finset (L→P)) (U : Finset P) (j : ℕ) (τ : P→ℝ) (W : ℝ)
    (hF : ∀f∈F,StrictMono f)
    (hproj : ∀ B T, B∈U.powersetCard j → T∈(Finset.univ : Finset L).powersetCard j →
      ∑r∈(fibre F U B T).image (projectFree T),∏i,τ (r i)≤W) :
    (∑ f∈F.filter (fun f=>(oldSlots U f).card=j),
      ∏i : {i // i∉oldSlots U f},τ (f i.1)) ≤
      (Nat.choose U.card j : ℝ) * (Nat.choose (Fintype.card L) j : ℝ) * W := by
  classical
  let M := F.filter (fun f=>(oldSlots U f).card=j)
  let S := (U.powersetCard j).product ((Finset.univ : Finset L).powersetCard j)
  let r := fun f : L→P => (oldPrimes U f,oldSlots U f)
  let wt := fun f : L→P => ∏i : {i // i∉oldSlots U f},τ (f i.1)
  have hs (f : L→P) : oldPrimes U f ⊆ U := by
    intro p hp
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hp
    exact (mem_filter.mp hi).2
  have hm : ∀f∈M,r f∈S := by
    intro f hf
    obtain ⟨hf,he⟩:=mem_filter.mp hf
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨hs f,(old_length U f (hF f hf)).trans he⟩,
      mem_powersetCard.mpr ⟨subset_univ _,he⟩⟩
  have hset (B : Finset P) (T : Finset L) (hT : T.card=j) :
      M.filter (fun f=>r f=(B,T))=fibre F U B T := by
    ext f
    simp only [M,r,fibre,mem_filter,Prod.mk.injEq]
    constructor
    · exact fun h=>⟨h.1.1,h.2⟩
    · intro h
      exact ⟨⟨h.1,by rw [h.2.2,hT]⟩,h.2⟩
  change ∑ f∈M,wt f≤_
  calc
    _ = ∑k∈S,∑ f∈M.filter (fun f=>r f=k),wt f :=
      (sum_fiberwise_of_maps_to hm _).symm
    _ ≤ ∑_k∈S,W := by
      apply sum_le_sum
      rintro ⟨B,T⟩ hk
      obtain ⟨hB,hT⟩:=mem_product.mp hk
      rw [hset B T (mem_powersetCard.mp hT).2]
      have heq : ∑ f∈fibre F U B T,wt f =
        ∑ f∈fibre F U B T,∏i : {i // i∉T},τ (f i.1) := by
        apply sum_congr rfl
        intro f hf
        have he := (mem_filter.mp hf).2.2
        subst T
        rfl
      rw [heq]
      exact fibre_weight F U B T τ W hF (hproj B T hB hT)
    _ = _ := by simp [S,card_powersetCard,Nat.cast_mul,mul_assoc]

end
end DotJac20261227.Eq175Overlap
#print axioms DotJac20261227.Eq175Overlap.overlap_bound