import DotJac20261227.DayThinObservationBridge231
import DotJac20261227.DayThinQualificationTiny231
import DotJac20261227.Eq1946ActualSchemeEquiv

open Finset Real
open scoped BigOperators
namespace DotJac20261227.DayThinActualFamily231
open DotJac20261227.DayThinBetaWalkFields230 DotJac20261227.DayThinTestingLeaves230
open DotJac20261227.Eq1946ActualSchemeFinite DotJac20261227.Eq1946ActualSchemeTests
open DotJac20261227.Eq1946ActualSchemeEquiv DotJac20261227.DayThinCanonicalWalk230
open DotJac20261227.DayCanonicalActualRetention230 (ActualWalk parameterA)
open DotJac20261227.DayThinQualification231
noncomputable section
open Classical

abbrev LayerSample (w:ℝ) := Fin (height w) → Finset ℕ
abbrev Selection (w:ℝ) := Finset (Fin (height w) × ℕ)

def layerSample (w δ:ℝ) (S:Selection w) : LayerSample w :=
  fun i=>(testP w δ).filter fun p=>(i,p)∈S

lemma layerSample_subset (w δ:ℝ) (S:Selection w) (i:Fin (height w)) :
    layerSample w δ S i ⊆ testP w δ := filter_subset ..

/-- The source sampling scheme contains precisely all selected primes
in each actual layer, with a bijection to the full finite Bernoulli
assignment. This allows the very same population to be used for both
Lemma231 and Lemma232; no fresh probability measure is introduced. -/
theorem layerSample_inj (w δ:ℝ) :
    Set.InjOn (layerSample w δ) {S : Selection w | S∈(choices w δ).powerset} := by
  intro S hS T hT he
  ext a
  rcases a with ⟨i,p⟩
  have hpS : (i,p)∈S→p∈testP w δ:=fun h=>(mem_product.mp (mem_powerset.mp hS h)).2
  have hpT : (i,p)∈T→p∈testP w δ:=fun h=>(mem_product.mp (mem_powerset.mp hT h)).2
  have hh:=congrArg (fun L:LayerSample w=>p∈L i) he
  simp only [layerSample,mem_filter] at hh
  constructor
  · intro h
    exact (Eq.mp hh ⟨hpS h,h⟩).2
  · intro h
    exact (Eq.mpr hh ⟨hpT h,h⟩).2

def picked (w:ℝ) (L:LayerSample w) (I:List ℕ) : Prop :=
  ∀i:Fin (height w),i.val < I.length → pick I i.val∈L i

def GAt (w δ R lam:ℝ) (e₀:Bool) (L:LayerSample w) (n:ℕ):Finset (List ℕ) :=
  (listsAt (testP w δ) n).filter (fun I=>isW w δ R lam e₀ false I ∧ picked w L I)

def LAt (w δ R lam:ℝ) (e₀:Bool) (L:LayerSample w) (n:ℕ):Finset (List ℕ) :=
  (terminalAt w δ R lam e₀ n).filter (picked w L)

def row (w δ R lam:ℝ) (e₀:Bool) (I:List ℕ):Finset ℕ :=
  (testP w δ).filter fun t=>canExtend w δ R lam e₀ t I

lemma walk_mem_test {w δ R lam r b C:ℝ} {e₀ e:Bool} {I:List ℕ}
    (hp:ActualWalk w δ R lam e₀ I r b C e) : ∀p∈I,p∈testP w δ := by
  intro p h
  exact (DayThinTestingState231.actual_state_fields (actual_walk_iff.mpr hp)).2.2.1
    (List.mem_toFinset.mpr h)

lemma mem_GAt {w δ R lam:ℝ} {e₀:Bool} {L:LayerSample w} {n:ℕ} {I:List ℕ} :
    I∈GAt w δ R lam e₀ L n ↔
      I.length=n ∧ (∃r b C e,ActualWalk w δ R lam e₀ I r b C e) ∧ picked w L I := by
  unfold GAt
  rw [mem_filter,mem_listsAt]
  unfold isW
  constructor
  · rintro ⟨⟨hlen,_⟩,⟨⟨r,b,C,e,hp,_⟩,hsel⟩⟩
    exact ⟨hlen,⟨r,b,C,e,hp⟩,hsel⟩
  · rintro ⟨hlen,⟨r,b,C,e,hp⟩,hsel⟩
    exact ⟨⟨hlen,walk_mem_test hp⟩,⟨⟨r,b,C,e,hp,by simp⟩,hsel⟩⟩

lemma mem_LAt {w δ R lam:ℝ} {e₀:Bool} {L:LayerSample w} {n:ℕ} {I:List ℕ} :
    I∈LAt w δ R lam e₀ L n ↔
      I.length=n ∧ isW w δ R lam e₀ true I ∧ picked w L I := by
  unfold LAt
  rw [mem_filter,canonical_terminalAt_iff]
  unfold isW
  constructor
  · rintro ⟨⟨hlen,r,b,C,e,hp,htr⟩,hsel⟩
    exact ⟨hlen,⟨r,b,C,e,hp,fun _=>by simpa [hlen] using htr⟩,hsel⟩
  · rintro ⟨hlen,⟨r,b,C,e,hp,htr⟩,hsel⟩
    exact ⟨⟨hlen,r,b,C,e,hp,by simpa [hlen] using htr rfl⟩,hsel⟩

lemma LAt_subset_GAt (w δ R lam:ℝ) (e₀:Bool) (L:LayerSample w) (n:ℕ) :
    LAt w δ R lam e₀ L n ⊆ GAt w δ R lam e₀ L n := by
  intro I hI
  obtain ⟨h,⟨r,b,C,e,hp,_⟩,hsel⟩:=mem_LAt.mp hI
  exact mem_GAt.mpr ⟨h,⟨r,b,C,e,hp⟩,hsel⟩

lemma picked_iff_selected {w:ℝ} (L:LayerSample w) {n:ℕ} (hn:n ≤ height w) {I:List ℕ} (hI:I.length=n):
    picked w L I ↔ listSelected L n hn I := by
  constructor
  · intro hp
    refine ⟨hI,?_⟩
    intro i
    have hi:i.val < I.length:=hI.symm ▸ i.isLt
    simpa only [pick_valid hi] using hp ⟨i.val,i.isLt.trans_le hn⟩ hi
  · rintro ⟨he,hp⟩ i hi
    let j:Fin n:=⟨i.val,hI ▸ hi⟩
    simpa only [pick_valid hi] using hp j

/-- Exact equality of the lists in the finite independently certified
W tests and the actual original layer, for both W variants. -/
theorem Wfamily_eq {w δ R lam:ℝ} (e₀:Bool) (L:LayerSample w)
    (hf:∀p : Coord L,(-1:ℤ) ≤ ⌊log (x w (value L p))⌋ ∧
      ⌊log (x w (value L p))⌋ ≤ (⌈log w⌉₊:ℤ)) {n:ℕ} (hn:n ≤ height w) :
    ((columns L w hf n hn (isW w δ R lam e₀ false)).family.image (numList L))=GAt w δ R lam e₀ L n ∧
    ((columns L w hf n hn (isW w δ R lam e₀ true)).family.image (numList L))=LAt w δ R lam e₀ L n := by
  constructor
  · ext I
    rw [column_image_exact,mem_GAt]
    unfold listSelected isW
    constructor
    · rintro ⟨⟨r,b,C,e,hp,_⟩,hI,hsel⟩
      exact ⟨hI,⟨r,b,C,e,hp⟩,(picked_iff_selected L hn hI).mpr ⟨hI,hsel⟩⟩
    · rintro ⟨hI,⟨r,b,C,e,hp⟩,hsel⟩
      exact ⟨⟨r,b,C,e,hp,by simp⟩,(picked_iff_selected L hn hI).mp hsel⟩
  · ext I
    rw [column_image_exact,mem_LAt]
    constructor
    · rintro ⟨hw,hI,hsel⟩
      exact ⟨hI,hw,(picked_iff_selected L hn hI).mpr ⟨hI,hsel⟩⟩
    · rintro ⟨hI,hw,hsel⟩
      exact ⟨hw,(picked_iff_selected L hn hI).mp hsel⟩

/-- Appending the next actually selected prime changes only the next
layer selection test. All earlier coordinates remain precisely fixed. -/
theorem picked_append (w:ℝ) (L:LayerSample w) (I:List ℕ) (p:ℕ) (hn:I.length < height w) :
    picked w L (I++[p]) ↔ picked w L I ∧ p∈L ⟨I.length,hn⟩ := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro i hi
      have hh:=h i (by simp;omega)
      rwa [pick_append_left I p i.val hi] at hh
    · have hh:=h ⟨I.length,hn⟩ (by simp)
      rwa [pick_append_last] at hh
  · rintro ⟨h,hp⟩ i hi
    have hi':i.val ≤ I.length:=by simp at hi;omega
    rcases lt_or_eq_of_le hi' with hlt|heq
    · rw [pick_append_left I p i.val hlt]
      exact h i hlt
    · have hei:i=⟨I.length,hn⟩:=Fin.ext heq
      subst i
      rw [pick_append_last]
      exact hp

/-- The actual next-layer list family, with no omitted children and no
multiple representations, is the append-image of the selected actual
retained predecessor rows. -/
theorem children_exact {w δ R lam:ℝ} (e₀:Bool) (L:LayerSample w) {n:ℕ} (hn:n < height w) :
    GAt w δ R lam e₀ L (n+1)=
      (((GAt w δ R lam e₀ L n)×ˢ(L ⟨n,hn⟩)).filter
        (fun I=>I.2∈row w δ R lam e₀ I.1)).image (fun I=>I.1++[I.2]) := by
  ext I
  constructor
  · intro hI
    obtain ⟨hlen,hwalk,hsel⟩:=mem_GAt.mp hI
    have hnon:I≠[]:=by intro he;rw [he] at hlen;simp at hlen
    let K:=I.dropLast
    let p:=I.getLast hnon
    have he:K++[p]=I:=List.dropLast_append_getLast hnon
    have hlenK:K.length=n:=by rw [←he] at hlen;simp at hlen;omega
    have hnK:K.length < height w:=hlenK.symm ▸ hn
    have hcan:canExtend w δ R lam e₀ p K:=(extend_iff_child w δ R lam e₀ p K).mpr (he.symm ▸ hwalk)
    have hcan' := hcan
    obtain ⟨r,b,C,e,hp,_,_,ht,_,_⟩:=hcan'
    obtain ⟨hselK,hselp⟩:=(picked_append w L K p hnK).mp (he.symm ▸ hsel)
    have hh : p∈L ⟨n,hn⟩:=by simpa only [hlenK] using hselp
    refine mem_image.mpr ⟨(K,p),mem_filter.mpr ⟨mem_product.mpr ⟨mem_GAt.mpr ⟨hlenK,⟨r,b,C,e,hp⟩,hselK⟩,hh⟩,mem_filter.mpr ⟨ht,hcan⟩⟩,he⟩
  · intro hI
    obtain ⟨⟨K,p⟩,hmem,rfl⟩:=mem_image.mp hI
    obtain ⟨hK,hp⟩:=mem_product.mp (mem_filter.mp hmem).1
    obtain ⟨hKlen,_,hsel⟩:=mem_GAt.mp hK
    have hcan:canExtend w δ R lam e₀ p K:=(mem_filter.mp (mem_filter.mp hmem).2).2
    have hnK:K.length < height w:=hKlen.symm ▸ hn
    exact mem_GAt.mpr ⟨by simp [hKlen],(extend_iff_child w δ R lam e₀ p K).mp hcan,
      (picked_append w L K p hnK).mpr ⟨hsel,by simpa only [hKlen] using hp⟩⟩

lemma append_pair_injective : Function.Injective (fun I:List ℕ×ℕ=>I.1++[I.2]) := by
  intro I J he
  have hh:=congrArg List.getLast? he
  simp at hh
  change I.1++[I.2]=J.1++[J.2] at he
  have he' : I.1++[J.2]=J.1++[J.2]:=by simpa only [hh] using he
  exact Prod.ext (List.append_cancel_right he') hh

#print axioms layerSample_inj
#print axioms mem_GAt
#print axioms mem_LAt
#print axioms LAt_subset_GAt
#print axioms Wfamily_eq
#print axioms picked_append
#print axioms children_exact
#print axioms append_pair_injective
end
end DotJac20261227.DayThinActualFamily231
