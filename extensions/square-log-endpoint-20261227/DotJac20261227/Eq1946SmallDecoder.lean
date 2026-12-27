import DotJac20261227.Eq1946SmallPushMass
import DotJac20261227.Eq1946ActualRelative

/-! Literal Ω decoder for the 175.3 classApprox population. Pointwise
equivalence to the signed m row and complete k0 row, not an assumed law. -/
namespace DotJac20261227.Eq1946SmallDecoder
open Finset DotJac20261227.Eq1946SmallPushforward
open DotJac20261227.Eq1946SmallRealRows DotJac20261227.Eq1946SmallFullLaw
open DotJac20261227.Eq1946ActualRelative DotJac20261227.Eq1939SourceVariance
open DotJac20261227.Eq1941ActualColumn
open scoped BigOperators Classical
noncomputable section

variable {I : Type*} 

def decoder (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : I→ℕ) (hq : ∀i,0<q i)
    (H : ℕ) (M : ℤ) (b0 b1 : ∀t:ℕ,ZMod t) (p0 u1 h1 : ∀t:ℕ,(ZMod t)ˣ)
    (n k : ℕ) : Ω A q :=
  (fun t=>finResidue H M b0 b1 p0 u1 h1 n k t.val (hA t.val t.property).pos,
    fun i=>finResidue H M b0 b1 p0 u1 h1 n k (q i) (hq i))

/-- Genuine survivorCount and literal prescribed large coordinates. -/
theorem decoder_class (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : I→ℕ) (hq : ∀i,0<q i)
    (J H : ℕ) (M : ℤ) (b0 b1 : ∀t:ℕ,ZMod t) (p0 u1 h1 : ∀t:ℕ,(ZMod t)ˣ)
    (n k : ℕ) (X : Finset ℕ) (C : Finset I) (fix : ∀i,Fin (q i)) :
    classEvent J A q X C fix (decoder A hA q hq H M b0 b1 p0 u1 h1 n k) ↔
      X⊆range J ∧
      (∀ t∈A,∀ x∈X,(x:ZMod t)≠residue H M b0 b1 p0 u1 h1 n k t) ∧
      (∀ i∈C,(((fix i).val:ℕ):ZMod (q i))=residue H M b0 b1 p0 u1 h1 n k (q i)) := by
  unfold classEvent
  simp only [survivors_actual,actualSmall,mem_filter]
  constructor
  · rintro ⟨hs,hbig⟩
    refine ⟨fun x hx=>(hs x hx).1,?_,?_⟩
    · intro t ht x hx he
      have hh := (hs x hx).2 t ht
      have hp := (hA t ht).pos
      have hres := (finResidue_val_eq H M b0 b1 p0 u1 h1 n k t hp x).mpr he
      change ¬x%t=specified A (decoder A hA q hq H M b0 b1 p0 u1 h1 n k).1 t%t at hh
      rw [specified, dite_eq_left ht] at hh
      change ¬x%t=(finResidue H M b0 b1 p0 u1 h1 n k t hp).val%t at hh
      rw [Nat.mod_eq_of_lt (finResidue H M b0 b1 p0 u1 h1 n k t hp).isLt] at hh
      exact hh hres.symm
    · intro i hi
      have he := congrArg Fin.val (hbig i hi)
      have he' : (finResidue H M b0 b1 p0 u1 h1 n k (q i) (hq i)).val=(fix i).val%(q i) := by
        rw [Nat.mod_eq_of_lt (fix i).isLt]
        exact he
      exact (finResidue_val_eq H M b0 b1 p0 u1 h1 n k (q i) (hq i) (fix i).val).mp he'
  · rintro ⟨hX,hs,hbig⟩
    refine ⟨?_,?_⟩
    · intro x hx
      refine ⟨hX hx,?_⟩
      intro t ht he
      have hp := (hA t ht).pos
      change x%t=specified A (decoder A hA q hq H M b0 b1 p0 u1 h1 n k).1 t%t at he
      rw [specified,dite_eq_left ht] at he
      change x%t=(finResidue H M b0 b1 p0 u1 h1 n k t hp).val%t at he
      rw [Nat.mod_eq_of_lt (finResidue H M b0 b1 p0 u1 h1 n k t hp).isLt] at he
      exact hs t ht x hx ((finResidue_val_eq H M b0 b1 p0 u1 h1 n k t hp x).mp he.symm)
    · intro i hi
      apply Fin.ext
      have he := (finResidue_val_eq H M b0 b1 p0 u1 h1 n k (q i) (hq i) (fix i).val).mpr (hbig i hi)
      rw [Nat.mod_eq_of_lt (fix i).isLt] at he
      exact he

/-- The large fixed classes can be rendered as an ordinary prime-keyed
integer function. Pairwise distinct q coordinates make this consistent. -/
theorem fixed_render (q : I→ℕ) (hq : Function.Injective q) (fix : ∀ i,Fin (q i)) :
    ∃ j : ℕ→ℤ,∀ i, j (q i)=(fix i).val := by
  classical
  let j : ℕ→ℤ := fun t=>if h : ∃ i,q i=t then (fix (Classical.choose h)).val else 0
  refine ⟨j,?_⟩
  intro i
  have he : ∃ a,q a=q i := ⟨i,rfl⟩
  have hh : Classical.choose he=i := hq (Classical.choose_spec he)
  simp only [j,dite_eq_left he]
  exact congrArg (fun a : I => ((fix a).val:ℤ)) hh

/-- Complete pointwise equivalence between the actual two integer rows
and the named Ω class event. The test indices X are within the tested J
window. Split sets are formed by divisibility of the same H. -/
theorem concrete_preimage (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : I→ℕ) (hq : ∀i,0<q i)
    (J Jm H : ℕ) (M : ℤ) (T0 : Finset ℕ)
    (b0 b1 : ∀t:ℕ,ZMod t) (p0 u1 h1 : ∀t:ℕ,(ZMod t)ˣ)
    (n k : ℕ) (X : Finset ℕ) (hX : X⊆range J) (C : Finset I) (fix : ∀i,Fin (q i))
    (j : ℕ→ℤ) (hj : ∀i∈C,j (q i)=(fix i).val) :
    (n∈range Jm ∧ (M+(n:ℤ)).natAbs.Coprime H ∧ k∈range (∏t∈T0,t) ∧
      classEvent J A q X C fix (decoder A hA q hq H M b0 b1 p0 u1 h1 n k)) ↔
    n∈actualEvent Jm H M ((C.image q).filter (fun t=>¬t∣H)) (A.filter (fun t=>¬t∣H))
      b1 u1 h1 j (X.image Int.ofNat) ∧
    k∈actualKEvent T0 ((C.image q).filter (fun t=>t∣H)) (A.filter (fun t=>t∣H))
      b0 p0 j (X.image Int.ofNat) := by
  let B := C.image q
  let B0 := B.filter (fun t=>t∣H)
  let B1 := B.filter (fun t=>¬t∣H)
  let S0 := A.filter (fun t=>t∣H)
  let S1 := A.filter (fun t=>¬t∣H)
  have hB : B0∪B1=B := by
    ext t
    simp only [B0,B1,mem_union,mem_filter]
    tauto
  have hS : S0∪S1=A := by
    ext t
    simp only [S0,S1,mem_union,mem_filter]
    tauto
  change _ ↔ n∈actualEvent Jm H M B1 S1 b1 u1 h1 j (X.image Int.ofNat) ∧
    k∈actualKEvent T0 B0 S0 b0 p0 j (X.image Int.ofNat)
  rw [class_preimage Jm H M T0 B0 S0 B1 S1
    (fun t ht=>(mem_filter.mp ht).2) (fun t ht=>(mem_filter.mp ht).2)
    (fun t ht=>(mem_filter.mp ht).2) (fun t ht=>(mem_filter.mp ht).2)
    b0 b1 p0 u1 h1 j j (X.image Int.ofNat) n k,hB,hS]
  simp only [ite_self]
  rw [decoder_class A hA q hq J H M b0 b1 p0 u1 h1 n k X C fix,and_iff_right hX]
  have heB :
      (∀ i∈C,(((fix i).val:ℕ):ZMod (q i))=residue H M b0 b1 p0 u1 h1 n k (q i)) ↔
      ∀ t∈B,(j t:ZMod t)=residue H M b0 b1 p0 u1 h1 n k t := by
    constructor
    · intro hb t ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      rw [hj i hi,Int.cast_natCast]
      exact hb i hi
    · intro hb i hi
      have hh := hb (q i) (mem_image_of_mem q hi)
      rwa [hj i hi,Int.cast_natCast] at hh
  have heS :
      (∀t∈A,∀x∈X,(x:ZMod t)≠residue H M b0 b1 p0 u1 h1 n k t) ↔
      ∀t∈A,∀x∈X.image Int.ofNat,(x:ZMod t)≠residue H M b0 b1 p0 u1 h1 n k t := by
    constructor
    · intro hs t ht x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      change ((i:ℤ):ZMod t)≠_
      rw [Int.cast_natCast]
      exact hs t ht i hi
    · intro hs t ht i hi
      have hh := hs t ht (Int.ofNat i) (mem_image_of_mem Int.ofNat hi)
      change ((i:ℤ):ZMod t)≠_ at hh
      rw [Int.cast_natCast] at hh
      exact hh
  rw [heB,heS]
  tauto

end
end DotJac20261227.Eq1946SmallDecoder



