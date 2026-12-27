import DotJac20261227.DayThinObservables231
import DotJac20261227.DayThinCanonicalWalk230
import DotJac20261227.Eq1946ActualSchemeTests

open Finset JacobsthalQueue.ColumnJointMoments JacobsthalQueue.ResidueMoments
open scoped BigOperators
namespace DotJac20261227.DayThinObservationBridge231
open DotJac20261227.Eq1946ActualSchemeFinite DotJac20261227.Eq1946ActualSchemeTests
open DotJac20261227.Eq1939SourceVariance DotJac20261227.Eq1941ActualColumn
open DotJac20261227.DayThinObservables231 DotJac20261227.DayThinTestingState231 DotJac20261227.Eq1944Integrated
noncomputable section
open Classical

lemma modEq_dvd_difference (j b p : ℕ) :
    j ≡ b [MOD p] ↔ (p:ℤ)∣(j:ℤ)-(b:ℤ) := by
  exact ⟨fun h=>Nat.modEq_iff_dvd.mp h.symm,fun h=>(Nat.modEq_iff_dvd.mpr h).symm⟩

lemma numList_set {h m:ℕ} (L:Fin h→Finset ℕ) (f:Fin m → Coord L):
    (numList L f).toFinset=(col f).image (value L) := by
  ext p
  simp only [List.mem_toFinset, numList, List.mem_ofFn, col, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨f i,⟨i,rfl⟩,rfl⟩
  · rintro ⟨q,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩

lemma numList_injective {h m:ℕ} (L:Fin h→Finset ℕ):
    Function.Injective (numList L (m:=m)) := by
  intro f g he
  funext i
  apply value_injective L
  have hg := congrArg (fun xs : List ℕ => xs[i.val]?) he
  simpa [numList] using hg

lemma product_eq {h m:ℕ} (L:Fin h→Finset ℕ) (f:Fin m → Coord L) (d:ℕ→ℝ):
    (∏p∈col f,d (value L p))=∏p∈(numList L f).toFinset,d p := by
  rw [numList_set]
  symm
  exact prod_image (value_injective L).injOn

/-- Every actual residue assignment on the selected scheme agrees
exactly with the integer source count if the full residue map restricts
to its selected and low coordinates. No distribution hypothesis. -/
theorem Wcolumn_hits {h m:ℕ} (L:Fin h→Finset ℕ) (f:Fin m → Coord L)
    (J:ℕ) (w:ℝ) (a:ℕ→ℤ)
    (ω:Small (smallPrimes w) × (∀p : Coord L,Fin (value L p)))
    (hA:∀t∈smallPrimes w,a t=(specified (smallPrimes w) ω.1 t:ℤ))
    (ha:∀p∈col f,a (value L p)=((ω.2 p).val:ℤ)):
    hitPositions (survivorCount J (smallPrimes w) ω.1) (value L) (col f) ω.2=
      zeroBase J (numList L f).toFinset (cutoffLow w) a := by
  rw [survivors_actual,numList_set]
  ext j
  simp only [hitPositions,actualSmall,zeroBase,mem_filter]
  have hlo : cutoffLow w = smallPrimes w := rfl
  rw [hlo]
  constructor
  · rintro ⟨⟨hj,hlo⟩,hs⟩
    refine ⟨hj,?_,?_⟩
    · rintro t ht
      obtain ⟨p,hp,rfl⟩:=mem_image.mp ht
      rw [ha p hp,←modEq_dvd_difference,Nat.ModEq,Nat.mod_eq_of_lt (ω.2 p).isLt]
      exact hs p hp
    · intro t ht
      rw [hA t ht,←modEq_dvd_difference]
      exact hlo t ht
  · rintro ⟨hj,hs,hlo⟩
    refine ⟨⟨hj,?_⟩,?_⟩
    · intro t ht
      have h' := hlo t ht
      rwa [hA t ht,←modEq_dvd_difference] at h'
    · intro p hp
      have h' := hs (value L p) (mem_image_of_mem _ hp)
      rwa [ha p hp,←modEq_dvd_difference,Nat.ModEq,Nat.mod_eq_of_lt (ω.2 p).isLt] at h'

theorem Z_eq_list {h m:ℕ} (L:Fin h→Finset ℕ) (f:Fin m → Coord L)
    (J:ℕ) (w:ℝ) (a:ℕ→ℤ)
    (ω:Small (smallPrimes w) × (∀p : Coord L,Fin (value L p)))
    (hA:∀t∈smallPrimes w,a t=(specified (smallPrimes w) ω.1 t:ℤ))
    (ha:∀p∈col f,a (value L p)=((ω.2 p).val:ℤ)):
    Z J (smallPrimes w) (value L) (Δ w ∘ value L) f ω=
      ΔWeight w (numList L f)*mCount J w a (numList L f) := by
  unfold Z ΔWeight mCount
  exact congrArg₂ (·*·) (product_eq L f (Δ w))
    (congrArg (fun S : Finset ℕ => (S.card:ℝ)) (Wcolumn_hits L f J w a ω hA ha))

theorem Wobs_eq_list {h G:ℕ} (L:Fin h→Finset ℕ)
    (D:DotJac20261227.Eq232IndependentDensity.Columns (P:=Coord L) G)
    (J:ℕ) (w:ℝ) (a:ℕ→ℤ)
    (ω:Small (smallPrimes w) × (∀p : Coord L,Fin (value L p)))
    (hA:∀t∈smallPrimes w,a t=(specified (smallPrimes w) ω.1 t:ℤ))
    (ha:∀p : Coord L,a (value L p)=((ω.2 p).val:ℤ)):
    DotJac20261227.Eq232IndependentDensity.Wobs D J (smallPrimes w) (value L) (Δ w ∘ value L) ω=
      Wobs J w a (D.family.image (numList L)) := by
  unfold DotJac20261227.Eq232IndependentDensity.Wobs Wobs
  rw [sum_image (numList_injective L).injOn]
  exact sum_congr rfl (fun f _=>Z_eq_list L f J w a ω hA (fun p _=>ha p))

/-- H tests deliberately do not use low-prime exclusions. An actual
extra prime that can extend the source column is outside its selected
set; replacing this single residue is exactly the tested AP. -/
theorem Hcolumn_hits {h m:ℕ} (L:Fin h→Finset ℕ) (f:Fin m → Coord L)
    (J t b:ℕ) (a:ℕ→ℤ) (ω:∀p : Coord L,Fin (value L p))
    (ha:∀p∈col f,a (value L p)=((ω p).val:ℤ))
    (ht:∀p∈col f,value L p≠t):
    hitPositions (DotJac20261227.Eq232ActualH.testedPositions J t b) (value L) (col f) ω =
      zeroBase J (insert t (numList L f).toFinset) ∅ (override a t b) := by
  rw [numList_set]
  ext j
  simp only [hitPositions,DotJac20261227.Eq232ActualH.testedPositions,zeroBase,mem_filter]
  constructor
  · rintro ⟨⟨hj,hb⟩,hs⟩
    refine ⟨hj,?_,fun p hp=>False.elim (Finset.notMem_empty p hp)⟩
    intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · rw [override,ite_eq_left rfl,←modEq_dvd_difference]
      exact hb
    · obtain ⟨q,hq,rfl⟩:=mem_image.mp hp
      rw [override,ite_eq_right (ht q hq),ha q hq,←modEq_dvd_difference,Nat.ModEq,Nat.mod_eq_of_lt (ω q).isLt]
      exact hs q hq
  · rintro ⟨hj,hs,_⟩
    refine ⟨⟨hj,?_⟩,?_⟩
    · have hh:=hs t (mem_insert_self _ _)
      rwa [override,ite_eq_left rfl,←modEq_dvd_difference] at hh
    · intro p hp
      have hh:=hs (value L p) (mem_insert_of_mem (mem_image_of_mem _ hp))
      rwa [override,ite_eq_right (ht p hp),ha p hp,←modEq_dvd_difference,Nat.ModEq,Nat.mod_eq_of_lt (ω p).isLt] at hh

theorem Hobs_eq_list {h G:ℕ} (L:Fin h→Finset ℕ)
    (T:DotJac20261227.Eq232IndependentDensity.HTest (P:=Coord L) G)
    (J:ℕ) (w:ℝ) (a:ℕ→ℤ) (ω:Small (smallPrimes w) × (∀p : Coord L,Fin (value L p)))
    (ha:∀p : Coord L,a (value L p)=((ω.2 p).val:ℤ))
    (ht:∀f∈T.D.family,∀p∈col f,value L p≠T.t)
    (he:T.extra=Δ w T.t):
    DotJac20261227.Eq232IndependentDensity.Hobs T J (smallPrimes w) (value L) (Δ w ∘ value L) ω=
      Hobs J w a (T.D.family.image (numList L)) T.t T.b := by
  unfold DotJac20261227.Eq232IndependentDensity.Hobs DotJac20261227.Eq232ActualH.H Hobs
  rw [he,sum_image (numList_injective L).injOn]
  congr 1
  apply sum_congr rfl
  intro f hf
  exact congrArg₂ (·*·) (product_eq L f (Δ w))
    (congrArg (fun S : Finset ℕ => (S.card:ℝ)) (Hcolumn_hits L f J T.t T.b a ω.2 (fun p _=>ha p) (ht f hf)))

/-- The independent W normalization is the exact original expected
sampled reciprocal weight, not merely a comparable asymptotic scale. -/
theorem Wtarget_eq_list {h G:ℕ} (L:Fin h→Finset ℕ)
    (D:DotJac20261227.Eq232IndependentDensity.Columns (P:=Coord L) G)
    (J:ℕ) (w δ R lam:ℝ) (e₀:Bool)
    (hwalk:∀f∈D.family,∃r b C e,
      DotJac20261227.DayCanonicalActualRetention230.ActualWalk w δ R lam e₀ (numList L f) r b C e):
    DotJac20261227.Eq232IndependentDensity.Wtarget D J (smallPrimes w) (value L) (Δ w ∘ value L)=
      mass J (smallPrimes w)*sPrime w (D.family.image (numList L)) := by
  unfold DotJac20261227.Eq232IndependentDensity.Wtarget sPrime
  rw [sum_image (numList_injective L).injOn,mul_sum]
  apply sum_congr rfl
  intro f hf
  obtain ⟨r,b,C,e,hp⟩:=hwalk f hf
  have hp':=DotJac20261227.DayThinCanonicalWalk230.actual_walk_iff.mpr hp
  unfold μ
  change ((mass J (smallPrimes w)*(∏p∈col f,Δ w (value L p)))/(∏p∈col f,(value L p:ℝ)))=_
  rw [product_eq L f (Δ w), product_eq L f (fun p=>(p:ℝ))]
  have hh:=mass_from_pathWeight hp' (mass J (smallPrimes w))
  unfold DotJac20261227.DayOuterModel170.mass at hh
  unfold ΔWeight
  change _ = mass J (smallPrimes w)*((∏p∈(numList L f).toFinset,Δ w p)*DotJac20261227.DayThinTestingLeaves230.pathWeight (numList L f))
  calc
    _=(∏p∈(numList L f).toFinset,Δ w p)*(mass J (smallPrimes w)/(∏p∈(numList L f).toFinset,(p:ℝ))) := by ring
    _=_ := by rw [hh];ring

#print axioms Wtarget_eq_list
#print axioms numList_set
#print axioms numList_injective
#print axioms product_eq
#print axioms Wcolumn_hits
#print axioms Z_eq_list
#print axioms Wobs_eq_list
#print axioms Hcolumn_hits
#print axioms Hobs_eq_list
end
end DotJac20261227.DayThinObservationBridge231
