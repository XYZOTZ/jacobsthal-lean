import DotJac20261227.DayStateSemantics170
import DotJac20261227.DaySourceGrid170
import DotJac20261227.MorningStopCertifiedGroup177

open Real Finset
open scoped BigOperators
namespace DotJac20261227.DayStopPolicy177
open DotJac20261227.DayFirstStop170 DotJac20261227.DaySourceGrid170
open DotJac20261227.DayScheduledOuter170 DotJac20261227.DayGenuineRoot170
open DotJac20261227.MorningStopTrace177 DotJac20261227.MorningStopCertifiedPath177
open DotJac20261227.MorningEqualLogBins170 DotJac20261227.PrimeNearFull177
open DotJac20261227.MorningStopScales177
noncomputable section
open Classical

def binPopulation (w δ : ℝ) (i : ℕ) :=
  primePopulation (edge w δ (i+1)) (edge w δ (i+1)-edge w δ i)

def labelAt (w δ : ℝ) (i : ℕ) := log (edge w δ i)/log w

def sourceAllowed (w δ α₃ : ℝ) (Y : ℕ) (i : ℕ) (f : Fraction) : Prop :=
  w^α₃≤ labelAt w δ i ∧ admissible w (cs w δ) Y f

def primeRecord (w δ α₃ : ℝ) (Y : ℕ) (A : ℕ→ℤ) (p : ℕ) : Option Fraction :=
  buildRecords (binPopulation w δ) A (sourceAllowed w δ α₃ Y) (idx w δ p)

/-- The first remembered record on the strictly descending path is the
largest selected marked prime. This definition does not rely on a guessed
enumeration or a future prefix. -/
def firstMarked (rec : ℕ→Option Fraction) (A : ℕ→ℤ) (s : Finset ℕ) (p : ℕ) (f : Fraction) : Prop :=
  p∈ s ∧ rec p=some f ∧ agrees A f p ∧
    ∀ q∈ s,p< q → ∀ g,¬(rec q=some g ∧ agrees A g q)

def recordOK (rec : ℕ→Option Fraction) (A : ℕ→ℤ) (s : Finset ℕ) : Prop :=
  ∃ p f,firstMarked rec A s p f ∧ ∀ q∈ s,agrees A f q

theorem selected_first_unique {rec : ℕ→Option Fraction} {A : ℕ→ℤ} {s : Finset ℕ}
    {p q : ℕ} {f g : Fraction} (hp : firstMarked rec A s p f) (hq : firstMarked rec A s q g) :
    p=q ∧ f=g := by
  have hpq : p=q := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl|hr
    · exact hp.2.2.2 q hq.1 hl g ⟨hq.2.1,hq.2.2.1⟩
    · exact hq.2.2.2 p hp.1 hr f ⟨hp.2.1,hp.2.2.1⟩
  subst q
  exact ⟨rfl,Option.some.inj (hp.2.1.symm.trans hq.2.1)⟩

def descending (path : ℕ→ℕ) (n : ℕ) : Prop :=
  ∀ j k,j< k → k< n → path k< path j

theorem first_mark_iff (rec : ℕ→Option Fraction) (A : ℕ→ℤ)
    (path : ℕ→ℕ) (n i : ℕ) (f : Fraction) (hpath : descending path n) (hi : i< n) :
    firstMarked rec A ((range n).image path) (path i) f ↔
      firstRecord (rec ∘ path) A path i f n := by
  constructor
  · intro h
    refine ⟨hi,⟨h.2.1,h.2.2.1⟩,?_⟩
    intro j hji g hm
    exact h.2.2.2 (path j) (mem_image_of_mem path (mem_range.mpr (hji.trans hi)))
      (hpath j i hji hi) g hm
  · intro h
    refine ⟨mem_image_of_mem path (mem_range.mpr hi),h.2.1.1,h.2.1.2,?_⟩
    intro q hq hpq g hg
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    have hjn := mem_range.mp hj
    have hji : j< i := by
      by_contra! hij
      rcases eq_or_lt_of_le hij with he|hl
      · subst j; exact lt_irrefl _ hpq
      · exact (lt_asymm hpq) (hpath i j hl hjn)
    exact h.2.2 j hji g hg

/-- The two record tests agree on every actual descending prefix. This is
needed for grouping stopped nodes after substituting one conforming prime. -/
theorem record_path_equiv (rec : ℕ→Option Fraction) (A : ℕ→ℤ) (path : ℕ→ℕ) (n : ℕ)
    (hpath : descending path n) :
    recordOK rec A ((range n).image path) ↔
      ∃ i f,firstRecord (rec ∘ path) A path i f n ∧ ∀ j< n,agrees A f (path j) := by
  constructor
  · rintro ⟨p,f,hp,hall⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp.1
    exact ⟨i,f,(first_mark_iff rec A path n i f hpath (mem_range.mp hi)).mp hp,
      fun j hj=> hall _ (mem_image_of_mem path (mem_range.mpr hj))⟩
  · rintro ⟨i,f,hi,hall⟩
    refine ⟨path i,f,(first_mark_iff rec A path n i f hpath hi.1).mpr hi,?_⟩
    intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    exact hall j (mem_range.mp hj)

/-- Literal §177.1 shape. The final prime is the least selected prime,
labels are distinct, and all tests use the actual fixed grid's tag. -/
def sourceShape (Y : ℕ) (lam z δ α₁ α₂ : ℝ) (s : Finset ℕ) : Prop :=
  let w := log z
  let l := tag w δ
  let R := param (initial Y lam z) (1/w^10) l s ∅ true
  s.card%2=0 ∧ s.card≤⌈100*log w⌉₊ ∧ Set.InjOn (idx w δ) ↑s ∧
    ∃ P∈ s,(∀ p∈ s,P≤ p) ∧ w^α₁≤ l P ∧ l P≤ w^α₂ ∧
      (206/100:ℝ)*l P≤ R ∧ R≤(216/100:ℝ)*l P

def sourceStop (Y : ℕ) (lam z δ α₁ α₂ α₃ : ℝ) (A : ℕ→ℤ) : Stop :=
  fun s _=> decide (sourceShape Y lam z δ α₁ α₂ s ∧
    recordOK (primeRecord (log z) δ α₃ Y A) A s)

theorem source_stop_empty (Y : ℕ) (lam z δ α₁ α₂ α₃ : ℝ) (A : ℕ→ℤ) (Q : Finset ℕ) :
    sourceStop Y lam z δ α₁ α₂ α₃ A ∅ Q=false := by
  simp [sourceStop,sourceShape]

/-- Exact record builder transport: only the segment index changes its
position in a descending label list; underlying prime populations and
qualifying fractions are definitionally identical. -/
theorem record_at_position (w δ α₃ : ℝ) (Y : ℕ) (A : ℕ→ℤ)
    (path : ℕ→ℕ) (i : ℕ) :
    primeRecord w δ α₃ Y A (path i) =
      buildRecords (fun j=> binPopulation w δ (idx w δ (path j))) A
        (fun j f=> sourceAllowed w δ α₃ Y (idx w δ (path j)) f) i := rfl

theorem stop_at_prefix (Y : ℕ) (lam z δ α₁ α₂ α₃ : ℝ) (A : ℕ→ℤ)
    (path : ℕ→ℕ) (n : ℕ) (Q : Finset ℕ) (hpath : descending path n) :
    sourceStop Y lam z δ α₁ α₂ α₃ A ((range n).image path) Q=true ↔
      stopOK (fun m=> sourceShape Y lam z δ α₁ α₂ ((range m).image path))
        (primeRecord (log z) δ α₃ Y A ∘ path) A path n := by
  simp only [sourceStop,decide_eq_true_eq,stopOK,record_path_equiv _ _ _ _ hpath]

end
end DotJac20261227.DayStopPolicy177
