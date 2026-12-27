import Mathlib

namespace DotJac20261227.MorningStopTrace177
open Finset
open scoped BigOperators Classical
noncomputable section

/-- (numerator, positive denominator); positivity/reduction is irrelevant for
the fiber equality, while the congruence below is exactly §176 (1948). -/
abbrev Fraction := ℤ × ℕ
def agrees (a : ℕ → ℤ) (f : Fraction) (p : ℕ) : Prop :=
  (p:ℤ) ∣ (f.2:ℤ)*a p-f.1

/-- All positions refer to one fixed label list. rec at a position is determined
by its label, not by the prime chosen inside that segment. -/
def marked (rec : ℕ→Option Fraction) (a : ℕ→ℤ) (path : ℕ→ℕ) (i : ℕ) (f : Fraction) : Prop :=
  rec i = some f ∧ agrees a f (path i)
def firstRecord (rec : ℕ→Option Fraction) (a : ℕ→ℤ) (path : ℕ→ℕ) (i : ℕ) (f : Fraction) (n : ℕ) : Prop :=
  i<n ∧ marked rec a path i f ∧ ∀ j < i, ∀ g, ¬ marked rec a path j g
/-- All shape tests from §177.1 (nonempty even node, n≤n₀, distinct
labels, (1915)) can be passed by a single predicate on the frozen label list. -/
def stopOK (shape : ℕ→Prop) (rec : ℕ→Option Fraction) (a : ℕ→ℤ) (path : ℕ→ℕ) (n : ℕ) : Prop :=
  shape n ∧ ∃ i f, firstRecord rec a path i f n ∧ ∀ j<n, agrees a f (path j)
def firstStop (shape : ℕ→Prop) (rec : ℕ→Option Fraction) (a : ℕ→ℤ) (path : ℕ→ℕ) (n : ℕ) : Prop :=
  stopOK shape rec a path n ∧ ∀ m<n, ¬stopOK shape rec a path m
def replace (path : ℕ→ℕ) (i v j : ℕ) := if j=i then v else path j

theorem firstRecord_unique {rec a path i f j g n m}
    (hf : firstRecord rec a path i f n) (hg : firstRecord rec a path j g m) :
    i=j ∧ f=g := by
  obtain ⟨_,⟨hri,hai⟩,hbeforei⟩ := hf
  obtain ⟨_,⟨hrj,haj⟩,hbeforej⟩ := hg
  have hij : i=j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact hbeforej i h f ⟨hri,hai⟩
    · exact hbeforei j h g ⟨hrj,haj⟩
  subst j
  exact ⟨rfl,Option.some.inj (hri.symm.trans hrj)⟩

/-- Replacing the remembered prime by any other conforming one preserves all
previous tests and all future marked fractions, including first-stop timing. -/
theorem replace_stop_iff {shape rec a path i f n v}
    (hfirst : firstRecord rec a path i f n) (hv : agrees a f v) (m : ℕ) :
    stopOK shape rec a (replace path i v) m ↔ stopOK shape rec a path m := by
  obtain ⟨hi,hmark,hbefore⟩ := hfirst
  have hfirst' : firstRecord rec a path i f n := ⟨hi,hmark,hbefore⟩
  have hmarkEq (j : ℕ) (g : Fraction) :
      marked rec a (replace path i v) j g ↔ marked rec a path j g := by
    by_cases hj : j=i
    · subst j
      by_cases hfg : f=g
      · subst g
        constructor
        · exact fun _ ↦ hmark
        · exact fun _ ↦ ⟨hmark.1,by simpa [replace] using hv⟩
      · have hneg : rec i ≠ some g := fun h ↦ hfg (Option.some.inj (hmark.1.symm.trans h))
        simp [marked,hneg]
    · simp [marked,replace,hj]
  have hrecordEq (j : ℕ) (g : Fraction) :
      firstRecord rec a (replace path i v) j g m ↔ firstRecord rec a path j g m := by
    simp only [firstRecord,hmarkEq]
  have agreeEq (j : ℕ) (g : Fraction) (hrec : firstRecord rec a path j g m) (k : ℕ) :
      agrees a g (replace path i v k) ↔ agrees a g (path k) := by
    by_cases hk : k=i
    · subst k
      have hg := (firstRecord_unique hfirst' hrec).2
      subst g
      simp [replace,hv,hmark.2]
    · simp [replace,hk]
  constructor
  · rintro ⟨hshape,j,g,hrec,hall⟩
    have hj := (hrecordEq j g).mp hrec
    exact ⟨hshape,j,g,hj,fun k hk ↦ (agreeEq j g hj k).mp (hall k hk)⟩
  · rintro ⟨hshape,j,g,hrec,hall⟩
    exact ⟨hshape,j,g,(hrecordEq j g).mpr hrec,fun k hk ↦ (agreeEq j g hrec k).mpr (hall k hk)⟩

theorem replaced_first_record {rec a path i f n v}
    (hfirst : firstRecord rec a path i f n) (hv : agrees a f v) :
    firstRecord rec a (replace path i v) i f n := by
  refine ⟨hfirst.1,⟨hfirst.2.1.1,by simpa [replace] using hv⟩,?_⟩
  intro j hj g hm
  apply hfirst.2.2 j hj g
  simpa [marked,replace,ne_of_lt hj] using hm

/-- Exact stopping group, not a one-way injection. Fix the labels, all primes
except the remembered one, its position and the original stopping length. -/
theorem firstStop_fiber {shape rec a path i f n} (B : Finset ℕ)
    (hfirst : firstRecord rec a path i f n) (hs : firstStop shape rec a path n) :
    B.filter (fun v ↦ agrees a f v) =
      B.filter (fun v ↦ firstRecord rec a (replace path i v) i f n ∧
        firstStop shape rec a (replace path i v) n) := by
  classical
  ext v
  simp only [mem_filter]
  constructor
  · rintro ⟨hb,hv⟩
    have eqv := replace_stop_iff (shape:=shape) hfirst hv
    exact ⟨hb,replaced_first_record hfirst hv,(eqv n).mpr hs.1,fun m hm ok ↦ hs.2 m hm ((eqv m).mp ok)⟩
  · rintro ⟨hb,hv,_⟩
    exact ⟨hb,by simpa [replace] using hv.2.1.2⟩

#print axioms firstRecord_unique
#print axioms replace_stop_iff
#print axioms replaced_first_record
#print axioms firstStop_fiber
end
end DotJac20261227.MorningStopTrace177


