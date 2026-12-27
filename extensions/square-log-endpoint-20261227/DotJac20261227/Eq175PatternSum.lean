import Mathlib

/-! Actual old-prime/old-position partition underlying (1942),(1944).
Strictly ordered columns cannot permute their old primes: once their
old positions and old-prime set are fixed, their remaining coordinates
determine the whole column. -/
open Finset
open scoped BigOperators
namespace DotJac20261227.Eq175PatternSum
noncomputable section
variable {L P : Type*} [LinearOrder L] [LinearOrder P]

/-- Strict monotonicity on the finite list of selected layers identifies
the assignment uniquely from its range, not from an extra ordering assumption. -/
theorem monotone_image_unique (T : Finset L) (f g : L→P)
    (hf : StrictMonoOn f (T:Set L)) (hg : StrictMonoOn g (T:Set L))
    (h : T.image f = T.image g) : ∀i∈T,f i=g i := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro i hi
    have ht : T.Nonempty := ⟨i,hi⟩
    let a := T.min' ht
    have ha : a∈T := min'_mem T ht
    have he : f a=g a := by
      obtain ⟨j,hj,hej⟩ := mem_image.mp (h ▸ mem_image_of_mem f ha)
      obtain ⟨k,hk,hek⟩ := mem_image.mp (h.symm ▸ mem_image_of_mem g ha)
      have h1 : g a≤g j := by
        rcases eq_or_lt_of_le (min'_le T j hj) with h|h
        · change a=j at h
          rw [h]
        · exact (hg ha hj h).le
      have h2 : f a≤f k := by
        rcases eq_or_lt_of_le (min'_le T k hk) with h|h
        · change a=k at h
          rw [h]
        · exact (hf ha hk h).le
      exact le_antisymm (h2.trans_eq hek) (h1.trans_eq hej)
    by_cases hia : i=a
    · simpa [hia] using he
    have hsub : T.erase a ⊂ T := erase_ssubset ha
    have eq : (T.erase a).image f = (T.erase a).image g := by
      ext x
      constructor
      · rintro hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
        obtain ⟨k,hk,hk'⟩ := mem_image.mp (h ▸ mem_image_of_mem f (mem_erase.mp hj).2)
        have hkne : k≠a := by
          intro hka
          subst k
          have hja : a<j := lt_of_le_of_ne (min'_le T j (mem_erase.mp hj).2) (Ne.symm (mem_erase.mp hj).1)
          exact (ne_of_lt (hf ha (mem_erase.mp hj).2 hja)) (he.trans hk')
        exact mem_image.mpr ⟨k,mem_erase.mpr ⟨hkne,hk⟩,hk'⟩
      · rintro hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
        obtain ⟨k,hk,hk'⟩ := mem_image.mp (h.symm ▸ mem_image_of_mem g (mem_erase.mp hj).2)
        have hkne : k≠a := by
          intro hka
          subst k
          have hja : a<j := lt_of_le_of_ne (min'_le T j (mem_erase.mp hj).2) (Ne.symm (mem_erase.mp hj).1)
          exact (ne_of_lt (hg ha (mem_erase.mp hj).2 hja)) (he.symm.trans hk')
        exact mem_image.mpr ⟨k,mem_erase.mpr ⟨hkne,hk⟩,hk'⟩
    apply ih (T.erase a) hsub
      (fun j hj k hk hlt => hf (mem_erase.mp hj).2 (mem_erase.mp hk).2 hlt)
      (fun j hj k hk hlt => hg (mem_erase.mp hj).2 (mem_erase.mp hk).2 hlt) eq
    exact mem_erase.mpr ⟨hia,hi⟩

variable [Fintype L]

def oldSlots (U : Finset P) (f : L→P) : Finset L :=
  univ.filter (fun i => f i∈U)

def oldPrimes (U : Finset P) (f : L→P) : Finset P :=
  (oldSlots U f).image f

theorem old_length (U : Finset P) (f : L→P) (hf : StrictMono f) :
    (oldPrimes U f).card = (oldSlots U f).card :=
  card_image_of_injective _ hf.injective

def fibre [DecidableEq (L→P)] (F : Finset (L→P)) (U B : Finset P) (T : Finset L) :=
  F.filter (fun f => oldPrimes U f=B ∧ oldSlots U f=T)

def projectFree (T : Finset L) (f : L→P) : {i // i∉T}→P := fun i=>f i.1

/-- Distinct columns cannot silently coalesce when their projections
delete precisely the old primes at these fixed old positions. -/
theorem proj_inj [DecidableEq (L→P)] (F : Finset (L→P)) (U B : Finset P)
    (T : Finset L) (hF : ∀f∈F,StrictMono f) :
    Set.InjOn (projectFree T) (fibre F U B T : Set (L→P)) := by
  intro f hf g hg heq
  have hf' := mem_filter.mp hf
  have hg' := mem_filter.mp hg
  have hIm : T.image f=T.image g := by
    have he1 : T.image f = B := by rw [← hf'.2.2];exact hf'.2.1
    have he2 : T.image g = B := by rw [← hg'.2.2];exact hg'.2.1
    exact he1.trans he2.symm
  have homo := monotone_image_unique T f g ((hF f hf'.1).strictMonoOn _) 
    ((hF g hg'.1).strictMonoOn _) hIm
  funext i
  by_cases hi : i∈T
  · exact homo i hi
  · exact congrFun heq ⟨i,hi⟩

/-- Under the true projected-layer weighted cardinality bound from (1931),
each fixed (old-prime-set,old-position-set) fiber contributes at most W;
there is no multiplicity for ways of permuting the shared primes. -/
theorem fibre_weight [DecidableEq (L→P)] (F : Finset (L→P)) (U B : Finset P)
    (T : Finset L) (τ : P→ℝ) (W : ℝ)
    (hF : ∀f∈F,StrictMono f)
    (hproj : ∑r∈(fibre F U B T).image (projectFree T), ∏i,τ (r i)≤W) :
    ∑f∈fibre F U B T, ∏i : {i // i∉T},τ (f i.1) ≤W := by
  simpa only [sum_image (proj_inj F U B T hF),projectFree] using hproj

end
end DotJac20261227.Eq175PatternSum
#print axioms DotJac20261227.Eq175PatternSum.monotone_image_unique
#print axioms DotJac20261227.Eq175PatternSum.proj_inj
#print axioms DotJac20261227.Eq175PatternSum.fibre_weight