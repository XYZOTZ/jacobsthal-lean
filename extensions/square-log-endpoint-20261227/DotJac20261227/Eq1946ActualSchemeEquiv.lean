import DotJac20261227.Eq1946ActualSchemeTests

/-! The chosen column function representation is a genuine bijection with
ordered numeric sampled lists. The "canExtend" family equals the original
condition that the appended actual path belongs to the next retained layer. -/
namespace DotJac20261227.Eq1946ActualSchemeEquiv
open Finset
open DotJac20261227.Eq1946ActualSchemeFinite DotJac20261227.Eq1946ActualSchemeTests
open DotJac20261227.DayCanonicalActualRetention230 DotJac20261227.DayCanonicalRetention230
open DotJac20261227.Eq1944Integrated
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 5500000

theorem numList_length {h m : ℕ} (L : Fin h → Finset ℕ) (f : Fin m → Coord L) :
    (numList L f).length=m := by simp [numList]

theorem numList_injective {h m : ℕ} (L : Fin h → Finset ℕ) :
    Function.Injective (numList (m:=m) L) := by
  intro f g he
  funext i
  apply value_injective L
  have hh := congrArg (fun l : List ℕ => l[i.val]?) he
  simpa [numList,i.isLt] using hh

theorem numList_toFinset {h m : ℕ} (L : Fin h → Finset ℕ) (f : Fin m → Coord L) :
    (numList L f).toFinset=(col f).image (value L) := by
  ext t
  rw [List.mem_toFinset,mem_image]
  constructor
  · intro ht
    have ht' : ∃ i : Fin m,value L (f i)=t := by simpa [numList] using ht
    obtain ⟨i,he⟩:=ht'
    exact ⟨f i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,he⟩
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨i,_,rfl⟩:=mem_image.mp hp
    exact List.mem_ofFn.mpr ⟨i,rfl⟩

def listSelected {h : ℕ} (L : Fin h → Finset ℕ) (m : ℕ) (hm : m≤h) (I : List ℕ) : Prop :=
  ∃ he:I.length=m,∀i:Fin m,I[i.val]'(he.symm ▸ i.isLt)∈L ⟨i.val,i.isLt.trans_le hm⟩

/-- Full numeric-list set equality, including the converse: every numeric
selected and retained list has one and only one column in the test. -/
theorem column_image_exact {h m : ℕ} (L : Fin h → Finset ℕ) (w : ℝ)
    (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
      ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ))
    (hm : m≤h) (R : List ℕ → Prop) (I : List ℕ) :
    I∈((columns L w hf m hm R).family.image (numList L)) ↔ R I ∧ listSelected L m hm I := by
  constructor
  · intro hi
    obtain ⟨f,hfmem,rfl⟩ := mem_image.mp hi
    obtain ⟨hR,hsel⟩ := (mem_columns L w hf hm R f).mp hfmem
    refine ⟨hR,numList_length L f,?_⟩
    intro i
    simp only [numList,List.getElem_ofFn]
    change value L (f i)∈L ⟨i.val,i.isLt.trans_le hm⟩
    exact hsel i
  · rintro ⟨hR,he,hsel⟩
    let f : Fin m → Coord L := fun i=>⟨I[i.val]'(he.symm ▸ i.isLt),mem_biUnion.mpr ⟨⟨i.val,i.isLt.trans_le hm⟩,mem_univ _,hsel i⟩⟩
    have hfI : numList L f=I := by
      apply List.ext_getElem
      · simpa [numList] using he.symm
      · intro n h₁ h₂
        have hn : n < m := by simpa [numList] using h₁
        simp only [numList,List.getElem_ofFn]
        rfl
    refine mem_image.mpr ⟨f,(mem_columns L w hf hm R f).mpr ⟨by rwa [hfI],fun i=>hsel i⟩,hfI⟩

theorem unique_column {h m : ℕ} (L : Fin h → Finset ℕ) (w : ℝ)
    (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
      ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ))
    (hm : m≤h) (R : List ℕ → Prop) (I : List ℕ) (hR : R I) (hsel : listSelected L m hm I) :
    ∃! f : Fin m → Coord L, f∈(columns L w hf m hm R).family ∧ numList L f=I := by
  obtain ⟨f,hmem,he⟩:=mem_image.mp ((column_image_exact L w hf hm R I).mpr ⟨hR,hsel⟩)
  exact ⟨f,⟨hmem,he⟩,fun g hg=>numList_injective L (hg.2.trans he.symm)⟩

/-- Exact source child/predecessor equivalence, including early and depth
truncation, strict numeric order and odd-parent retention. -/
theorem extend_iff_child (w δ R lam : ℝ) (e₀ : Bool) (t : ℕ) (I : List ℕ) :
    canExtend w δ R lam e₀ t I ↔ ∃ r b C e, ActualWalk w δ R lam e₀ (I++[t]) r b C e := by
  constructor
  · rintro ⟨r,b,C,e,hpath,hlen,hnot,ht,hord,hkeep⟩
    exact ⟨_,_,_,_,Walk.step hpath hlen hnot ht hord hkeep⟩
  · rintro ⟨r,b,C,e,hw⟩
    have hInv : ∀ (K : List ℕ) (r b C : ℝ) (e : Bool), ActualWalk w δ R lam e₀ K r b C e →
        K=I++[t] → canExtend w δ R lam e₀ t I := by
      intro K r b C e hpath hEq
      cases hpath with
      | root => simp at hEq
      | @step K r b C e p hpath hlen hnot hp hord hkeep =>
        have he := congrArg List.getLast? hEq
        simp at he
        subst p
        have hI : K=I := List.append_cancel_right hEq
        subst K
        exact ⟨r,b,C,e,hpath,hlen,hnot,hp,hord,hkeep⟩
    exact hInv (I++[t]) r b C e hw rfl

end
end DotJac20261227.Eq1946ActualSchemeEquiv