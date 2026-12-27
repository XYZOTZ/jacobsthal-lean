import DotJac20261227.Eq1946SmallPrimeBad
import DotJac20261227.Eq1962ActualSplit

/-! Exact equality of the two source partition conventions: the actual
small/selected large index sum and the distinct finite prime set. This
also supplies the actual coordinate reduction homomorphisms needed to
identify the large-height affine pattern with literal forbidden labels. -/
namespace DotJac20261227.Eq1946SelectedPrimeSplit
open Finset
open DotJac20261227.Eq1946SmallClassApproxDraft DotJac20261227.Eq1946SmallSourceMeasureGlueDraft
open DotJac20261227.Eq1946SmallPrimeBridgeDraft DotJac20261227.Eq1939SourceVariance
open DotJac20261227.Eq1962ActualSplit DotJac20261227.Eq1946ActualRelative
open OAI.Erdos970.NumberTheoryLean
open scoped BigOperators Classical
noncomputable section
variable {I : Type*} [Fintype I]

theorem index_prime_injective (A : Finset ℕ) (q : I→ℕ)
    (hq : Function.Injective q) (hc : Disjoint A ((univ : Finset I).image q)) :
    Function.Injective (rMod A q) := by
  rintro (i|i) (j|j) he
  · exact congrArg Sum.inl (Subtype.ext he)
  · exfalso
    exact (Finset.disjoint_left.mp hc i.property) (by
      change i.val=q j at he
      rw [he]
      exact mem_image_of_mem q (mem_univ j))
  · exfalso
    exact (Finset.disjoint_left.mp hc j.property) (by
      change q i=j.val at he
      rw [←he]
      exact mem_image_of_mem q (mem_univ i))
  · exact congrArg Sum.inr (hq he)

/-- Any predicate on the numeric prime is preserved by the exact
sum-index→distinct-prime image. -/
theorem source_partition_image (A : Finset ℕ) (q : I→ℕ) (E : ℕ→Prop) [DecidablePred E] :
    ((univ : Finset (Index A I)).filter (fun i=>E (rMod A q i))).image (rMod A q) =
      (testPrimes A q).filter E := by
  classical
  ext t
  rw [mem_image,mem_filter]
  constructor
  · rintro ⟨(i|i),hi,rfl⟩
    · exact ⟨mem_union_left _ i.property,(mem_filter.mp hi).2⟩
    · exact ⟨mem_union_right _ (mem_image_of_mem q (mem_univ i)),(mem_filter.mp hi).2⟩
  · rintro ⟨ht,hE⟩
    rcases mem_union.mp ht with htA|htq
    · exact ⟨Sum.inl ⟨t,htA⟩,mem_filter.mpr ⟨mem_univ _,hE⟩,rfl⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp htq
      exact ⟨Sum.inr i,mem_filter.mpr ⟨mem_univ _,hE⟩,rfl⟩

/-- The two source moduli are individually identical, not merely their
product; hence the same literal labels feed the small and large laws. -/
theorem source_moduli_eq_selected (A : Finset ℕ) (q : I→ℕ) (H : ℕ)
    (hq : Function.Injective q) (hc : Disjoint A ((univ : Finset I).image q)) :
    sourceT0 A q H=selectedT0 A q H ∧ sourceT1 A q H=selectedT1 A q H := by
  classical
  let m:=rMod A q
  have hinj := index_prime_injective A q hq hc
  have imageProd (E : ℕ→Prop) [DecidablePred E] :
      (∏i∈(univ : Finset (Index A I)).filter (fun i=>E (m i)),m i)=
        ∏t∈(testPrimes A q).filter E,t := by
    rw [←source_partition_image A q E,Finset.prod_image]
    intro i _ j _ he
    exact hinj he
  constructor
  · unfold sourceT0 Eq1962ActualSplit.part0 selectedT0 Eq1946SmallClassApproxDraft.part0
    calc
      _ = ∏ i∈(univ : Finset (Index A I)).filter (fun i=>rMod A q i∣H),rMod A q i := by
        symm
        exact Finset.prod_subtype _ (fun i=>by simp) _
      _ = _ := by simpa only [m] using imageProd (fun t=>t∣H)
  · unfold sourceT1 Eq1962ActualSplit.part1 selectedT1 Eq1946SmallClassApproxDraft.part1
    calc
      _ = ∏ i∈(univ : Finset (Index A I)).filter (fun i=>¬rMod A q i∣H),rMod A q i := by
        symm
        exact Finset.prod_subtype _ (fun i=>by simp) _
      _ = _ := by simpa only [m] using imageProd (fun t=>¬t∣H)

/-- Actual divisibility, squarefreeness and coprimality of the source
moduli for the large-height transfer. -/
theorem source_moduli_properties (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : I→ℕ)
    (hqP : ∀i,(q i).Prime) (hq : Function.Injective q) (hc : Disjoint A ((univ : Finset I).image q)) (H : ℕ) :
    0<sourceT0 A q H ∧ 0<sourceT1 A q H ∧ Squarefree (sourceT0 A q H) ∧
    sourceT0 A q H∣H ∧ (H*sourceT0 A q H).Coprime (sourceT1 A q H) := by
  obtain ⟨h0,h1⟩ := source_moduli_eq_selected A q H hq hc
  rw [h0,h1]
  obtain ⟨hp,hp',hd,hc'⟩ := selected_moduli_pos A q hA hqP H
  refine ⟨hp,hp',?_,hd,hc'⟩
  exact IntervalBoundingSieve.squarefree_primeSet_product _
    (fun t ht=>test_prime A q hA hqP t (mem_filter.mp ht).1)

theorem source_prime_dvd0 (A : Finset ℕ) (q : I→ℕ) (H t : ℕ)
    (hq : Function.Injective q) (hc : Disjoint A ((univ : Finset I).image q))
    (ht : t∈testPrimes A q) (hH : t∣H) : t∣sourceT0 A q H := by
  rw [(source_moduli_eq_selected A q H hq hc).1]
  exact dvd_prod_of_mem id (mem_filter.mpr ⟨ht,hH⟩)

theorem source_prime_dvd1 (A : Finset ℕ) (q : I→ℕ) (H t : ℕ)
    (hq : Function.Injective q) (hc : Disjoint A ((univ : Finset I).image q))
    (ht : t∈testPrimes A q) (hH : ¬t∣H) : t∣sourceT1 A q H := by
  rw [(source_moduli_eq_selected A q H hq hc).2]
  exact dvd_prod_of_mem id (mem_filter.mpr ⟨ht,hH⟩)

theorem source_coprime_moduli (A : Finset ℕ) (q : I→ℕ) (H u : ℕ)
    (hq : Function.Injective q) (hc : Disjoint A ((univ : Finset I).image q))
    (hu : ∀t∈testPrimes A q,u.Coprime t) :
    u.Coprime (sourceT0 A q H) ∧ u.Coprime (sourceT1 A q H) := by
  obtain ⟨h0,h1⟩ := source_moduli_eq_selected A q H hq hc
  rw [h0,h1]
  exact ⟨Nat.coprime_prod_right_iff.mpr (fun t ht=>hu t (mem_filter.mp ht).1),
    Nat.coprime_prod_right_iff.mpr (fun t ht=>hu t (mem_filter.mp ht).1)⟩

/-- Actual modulus reduction is precisely reduction of the canonical
natural representative. -/
theorem castHom_eq_valmod {T t : ℕ} [NeZero T] (hd : t∣T) (z : ZMod T) :
    ZMod.castHom hd (ZMod t) z=((z.val%t:ℕ):ZMod t) := by
  rw [ZMod.castHom_apply,ZMod.cast_eq_val]
  symm
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  simp [Nat.ModEq]

end
end DotJac20261227.Eq1946SelectedPrimeSplit
