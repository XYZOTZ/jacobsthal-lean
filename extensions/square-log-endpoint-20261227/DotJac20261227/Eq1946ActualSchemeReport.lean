import DotJac20261227.Eq1946ActualSchemeOmitted
import DotJac20261227.Eq1946ActualSchemeDetection

/-! Exact Boolean report of Lemma231 versus the fixed-scheme rare event
of Lemma232. All actual W tests and all H labels b<t are included, and
large-x labels are removed only by the proved deterministic theorem. -/
namespace DotJac20261227.Eq1946ActualSchemeReport
open Finset Filter
open OAI.Erdos970.ErdosInversePrimeBin OAI.Erdos970.ErdosVarianceSmallModel
open DotJac20261227.Eq1946ActualSchemeFinite DotJac20261227.Eq1946ActualSchemeBudget
open DotJac20261227.Eq1946ActualSchemeRarity DotJac20261227.Eq1946ActualSchemeDetection
open DotJac20261227.Eq1946ActualSchemeOmitted DotJac20261227.Eq1946ActualRelative
open DotJac20261227.Eq1946RelativeMoments DotJac20261227.Eq1939SourceVariance
open DotJac20261227.Eq232IndependentDensity DotJac20261227.Eq232FiniteTests
open DotJac20261227.Eq1946EffectiveSource DotJac20261227.Eq1946SmallLiteralSource
open DotJac20261227.Eq1946SmallActualHarmonic
open DotJac20261227.DayCanonicalActualRetention230 (cutoffBeta)
open JacobsthalQueue.ResidueMoments JacobsthalQueue.ColumnJointMoments JacobsthalQueue.ColumnExpectation JacobsthalQueue.ConditionedColumn
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 5000000

def allTestFails (w δ R lam : ℝ) (J : ℕ) (e₀ : Bool) (L : Fin (height w) → Finset ℕ)
    (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
      ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ)) (ω : Ω (smallPrimes w) (value L)) : Prop :=
  (∃i : WTag w,mass J (smallPrimes w)/w^6<
    |Wobs (Wplan w δ R lam e₀ L hf i) J (smallPrimes w) (value L) (Δ w ∘ value L) ω-
      Wtarget (Wplan w δ R lam e₀ L hf i) J (smallPrimes w) (value L) (Δ w ∘ value L)|) ∨
    ∃i : HTag w,i.2.1∈testP w δ ∧ i.2.2 < i.2.1 ∧ mass J (smallPrimes w)*w^25<
      Hobs (Hplan w δ R lam e₀ L hf i) J (smallPrimes w) (value L) (Δ w ∘ value L) ω

theorem scheme_bad_iff_tests (w δ R lam : ℝ) (J : ℕ) (e₀ : Bool) (L : Fin (height w) → Finset ℕ)
    (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
      ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ)) (ω : Ω (smallPrimes w) (value L)) :
    ω∈schemeBad w δ R lam J e₀ L hf ↔
      (∃i : WTag w,mass J (smallPrimes w)/w^6<
        |Wobs (Wplan w δ R lam e₀ L hf i) J (smallPrimes w) (value L) (Δ w ∘ value L) ω-
          Wtarget (Wplan w δ R lam e₀ L hf i) J (smallPrimes w) (value L) (Δ w ∘ value L)|) ∨
      ∃i∈Htags w δ,mass J (smallPrimes w)*w^25< Hobs (Hplan w δ R lam e₀ L hf i) J (smallPrimes w) (value L) (Δ w ∘ value L) ω := by
  have hω : ω∈pop (smallPrimes w) (value L) := by
    apply mem_product.mpr
    exact ⟨mem_univ _,by simp [assignments]⟩
  unfold schemeBad actualBad above WTags
  simp [hω]

/-- A source test fails iff the actual small-band rare set detects it.
No probability estimate is used to remove omitted H tests. -/
theorem all_test_report_iff_bad {δ lam : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hlam : lam≤3/2) :
    ∀ᶠ w : ℝ in atTop,∀ (R : ℝ) (J : ℕ) (e₀ : Bool),0<J  → 
      R-lam*Real.log w-1≤Real.log J/Real.log w  → 
      (if e₀ then 2*cutoffBeta w δ≤R else cutoffBeta w δ≤R)  → 
      ∀ (L : Fin (height w) → Finset ℕ),qualifies w δ L  → 
      ∀ (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
        ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ)) (ω : Ω (smallPrimes w) (value L)),
      allTestFails w δ R lam J e₀ L hf ω ↔ ω∈schemeBad w δ R lam J e₀ L hf := by
  filter_upwards [omitted_H_good hδ hδ' hlam] with w homit
  intro R J e₀ hJ hJlog hB L hQ hf ω
  rw [scheme_bad_iff_tests]
  unfold allTestFails
  constructor
  · intro h
    rcases h with hW|⟨i,ht,hb,hfail⟩
    · exact Or.inl hW
    · by_cases hsmall : x w i.2.1≤4*(height w:ℝ)+10
      · exact Or.inr ⟨i,(mem_Htags w δ i).mpr ⟨ht,hb,hsmall⟩,hfail⟩
      · exfalso
        exact hfail.not_ge (homit R J e₀ hJ hJlog hB L hQ.1 hQ.2 hf i ht (lt_of_not_ge hsmall) ω)
  · intro h
    rcases h with hW|⟨i,hi,hfail⟩
    · exact Or.inl hW
    · obtain ⟨ht,hb,_⟩ := (mem_Htags w δ i).mp hi
      exact Or.inr ⟨i,ht,hb,hfail⟩

/-- At a good actual outer prime, the full effective-label bad set
is exactly the literal selected tests, with no excluded-divisor term. -/
theorem literal_good_report_iff (w δ R lam : ℝ) (J : ℕ) (e₀ : Bool) (L : Fin (height w) → Finset ℕ)
    (hL : ∀i,L i⊆testP w δ)
    (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
      ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ))
    (X η : ℝ) (a : ℕ → ℕ) (r : ℚ) (qf : ℕ) (hP : ∀p∈primeBin X η,p.Prime)
    (p : goodPrimes (primeBin X η) (H a r qf)) :
    p.val∈actualLabelBad w δ R lam J e₀ L hL hf X η a r qf hP ↔
      literalDecoder (smallPrimes w) (fun t ht=>(small_primes_actual w t ht).1) (value L) (support_prime L w δ hL)
        p.val qf (primeK (primeBin X η) (H a r qf) (C0 a r qf) hP p) (bq a qf:ℤ) (fun t=>(a t:ℤ))∈schemeBad w δ R lam J e₀ L hf := by
  unfold actualLabelBad literalBadSet
  constructor
  · intro hp
    rcases mem_union.mp hp with hp|hp
    · obtain ⟨s,hs,he⟩ := mem_image.mp hp
      have hs' : s=p := Subtype.ext he
      subst s
      exact ((@Finset.mem_filter _ _ (fun _=>Classical.propDecidable _) _ _).mp hs).2
    · exact False.elim ((mem_filter.mp hp).2 (mem_filter.mp p.property).2)
  · intro hp
    exact mem_union.mpr (Or.inl (mem_image.mpr ⟨p,(@Finset.mem_filter _ _ (fun _=>Classical.propDecidable _) _ _).mpr ⟨mem_univ _,hp⟩,rfl⟩))

end
end DotJac20261227.Eq1946ActualSchemeReport