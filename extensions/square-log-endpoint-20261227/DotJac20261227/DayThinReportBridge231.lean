import DotJac20261227.DayThinPassing231
import DotJac20261227.DayThinSchemeWeight231
import DotJac20261227.Eq1946ActualSchemeReport

open Finset Real
open scoped BigOperators
namespace DotJac20261227.DayThinReportBridge231
open DotJac20261227.Eq1946ActualSchemeFinite DotJac20261227.Eq1946ActualSchemeTests
open DotJac20261227.Eq1946ActualSchemeEquiv DotJac20261227.Eq1946ActualSchemeBudget
open DotJac20261227.Eq1939SourceVariance DotJac20261227.Eq1944Integrated
open DotJac20261227.Eq1946ActualSchemeReport DotJac20261227.Eq1946ActualSchemeRarity
open DotJac20261227.Eq1946ActualSchemeDetection (qualifies)
open DotJac20261227.DayThinActualFamily231 DotJac20261227.DayThinPassing231
open DotJac20261227.DayThinObservationBridge231 DotJac20261227.DayThinSchemeWeight231
open DotJac20261227.DayThinMomentRows231
noncomputable section
open Classical

def Wfamily (w δ R lam:ℝ) (e₀:Bool) (L:LayerSample w) (i:WTag w):Finset (List ℕ):=
  if i.2 then LAt w δ R lam e₀ L i.1.val else GAt w δ R lam e₀ L i.1.val

/-- Both literal test columns are the exact actual list W statistic and
its actual normalized expectation, including height h. -/
theorem Wtest_eq (J:ℕ) (w δ R lam:ℝ) (e₀:Bool) (L:LayerSample w)
    (hf:∀p : Coord L,(-1:ℤ)  ≤  ⌊log (x w (value L p))⌋ ∧ ⌊log (x w (value L p))⌋  ≤  (⌈log w⌉₊:ℤ))
    (a:ℕ → ℕ) (ω:Small (smallPrimes w) × (∀p : Coord L,Fin (value L p)))
    (hA:∀t∈smallPrimes w,a t=specified (smallPrimes w) ω.1 t)
    (ha:∀p : Coord L,a (value L p)=(ω.2 p).val) (i:WTag w):
    DotJac20261227.Eq232IndependentDensity.Wobs (Wplan w δ R lam e₀ L hf i) J (smallPrimes w) (value L) (Δ w ∘ value L) ω-
      DotJac20261227.Eq232IndependentDensity.Wtarget (Wplan w δ R lam e₀ L hf i) J (smallPrimes w) (value L) (Δ w ∘ value L)=
    DotJac20261227.DayThinObservables231.Wobs J w (fun p=>(a p:ℤ)) (Wfamily w δ R lam e₀ L i)-
      mass J (smallPrimes w)*DotJac20261227.DayThinObservables231.sPrime w (Wfamily w δ R lam e₀ L i) := by
  let D:=Wplan w δ R lam e₀ L hf i
  have hwalk:∀f∈D.family,∃r b C e,DotJac20261227.DayCanonicalActualRetention230.ActualWalk w δ R lam e₀ (numList L f) r b C e:=by
    intro f hF
    have h':= (mem_columns L w hf (show i.1.val ≤ height w by have :=i.1.isLt;omega) _ f).mp hF
    obtain ⟨r,b,C,e,hp,_⟩:=h'.1
    exact ⟨r,b,C,e,hp⟩
  have hfamily:D.family.image (numList L)=Wfamily w δ R lam e₀ L i:=by
    obtain ⟨h0,h1⟩:=Wfamily_eq e₀ L hf (show i.1.val  ≤  height w by have :=i.1.isLt;omega)
    rcases i with ⟨n,e⟩
    cases e with
    | false=>exact h0
    | true=>exact h1
  change DotJac20261227.Eq232IndependentDensity.Wobs D J (smallPrimes w) (value L) (Δ w ∘ value L) ω-
      DotJac20261227.Eq232IndependentDensity.Wtarget D J (smallPrimes w) (value L) (Δ w ∘ value L)=_
  rw [Wobs_eq_list L D J w (fun p=>(a p:ℤ)) ω (fun t ht=>by exact_mod_cast hA t ht) (fun p=>by exact_mod_cast ha p),
    Wtarget_eq_list L D J w δ R lam e₀ hwalk,hfamily]

/-- Literal H_{m,t,b} equals the full unpresieved source count on the
actual retained predecessor lists, for every actual tested residue. -/
theorem Htest_eq (J:ℕ) (w δ R lam:ℝ) (e₀:Bool) (L:LayerSample w)
    (hf:∀p : Coord L,(-1:ℤ)  ≤  ⌊log (x w (value L p))⌋ ∧ ⌊log (x w (value L p))⌋  ≤  (⌈log w⌉₊:ℤ))
    (a:ℕ → ℕ) (ω:Small (smallPrimes w) × (∀p : Coord L,Fin (value L p)))
    (ha:∀p : Coord L,a (value L p)=(ω.2 p).val) (i:HTag w):
    DotJac20261227.Eq232IndependentDensity.Hobs (Hplan w δ R lam e₀ L hf i) J (smallPrimes w) (value L) (Δ w ∘ value L) ω=
      DotJac20261227.DayThinObservables231.Hobs J w (fun p=>(a p:ℤ)) (parents w δ R lam e₀ L i.1.val i.2.1) i.2.1 i.2.2 := by
  let T:=Hplan w δ R lam e₀ L hf i
  have ht:∀f∈T.D.family,∀p∈col f,value L p≠T.t:=by
    intro f hF p hp he
    have h':=(mem_columns L w hf i.1.isLt.le (canExtend w δ R lam e₀ i.2.1) f).mp hF
    obtain ⟨_,_,_,_,_,_,_,_,hord,_⟩:=h'.1
    have hmem:value L p∈numList L f:=by
      rw [←List.mem_toFinset,numList_set]
      exact mem_image_of_mem _ hp
    have hh:=hord _ hmem
    exact lt_irrefl _ (by rwa [he] at hh)
  change DotJac20261227.Eq232IndependentDensity.Hobs T J (smallPrimes w) (value L) (Δ w ∘ value L) ω=_
  rw [Hobs_eq_list L T J w (fun p=>(a p:ℤ)) ω (fun p=>by exact_mod_cast ha p) ht rfl]
  change _ = DotJac20261227.DayThinObservables231.Hobs J w (fun p=>(a p:ℤ))
    ((GAt w δ R lam e₀ L i.1.val).filter fun I=>i.2.1∈row w δ R lam e₀ I) i.2.1 i.2.2
  have hh:=Hfamily_eq (δ:=δ) (R:=R) (lam:=lam) e₀ L hf i.1.isLt.le i.2.1
  change T.D.family.image (numList L)=_ at hh
  rw [hh]
  rfl

/-- On the actual qualified sample, failure of the original finite
prefix test at height h is exactly the fixed-scheme all-test report.
The two W variants and each H test are linked by exact count identities. -/
theorem passed_iff_no_report (J:ℕ) (w δ R lam:ℝ) (e₀:Bool) (L:LayerSample w)
    (hq:qualifies w δ L)
    (hf:∀p : Coord L,(-1:ℤ)  ≤  ⌊log (x w (value L p))⌋ ∧ ⌊log (x w (value L p))⌋  ≤  (⌈log w⌉₊:ℤ))
    (a:ℕ → ℕ) (ω:Small (smallPrimes w) × (∀p : Coord L,Fin (value L p)))
    (hA:∀t∈smallPrimes w,a t=specified (smallPrimes w) ω.1 t)
    (ha:∀p : Coord L,a (value L p)=(ω.2 p).val):
    passed J w δ R lam (mass J (smallPrimes w)) e₀ a L (height w) ↔ ¬allTestFails w δ R lam J e₀ L hf ω:=by
  constructor
  · intro hp hfail
    rcases hfail with ⟨i,hbad⟩|⟨i,ht,hb,hbad⟩
    · have hw:Wpass J w δ R lam (mass J (smallPrimes w)) e₀ a L i.1.val:=
        (hp.2 _ (by have :=i.1.isLt;omega) (by have :=i.1.isLt;omega)).1
      rw [Wtest_eq J w δ R lam e₀ L hf a ω hA ha] at hbad
      rcases i with ⟨n,b⟩
      cases b with
      | false=>exact not_le_of_gt hbad hw.1
      | true=>exact not_le_of_gt hbad hw.2
    · have hh:Hpass J w δ R lam (mass J (smallPrimes w)) e₀ a L i.1.val:=
        (hp.2 _ i.1.isLt.le i.1.isLt.le).2 i.1.isLt
      rw [Htest_eq J w δ R lam e₀ L hf a ω ha] at hbad
      exact not_le_of_gt hbad (hh i.2.1 ht i.2.2 hb)
  · intro hno
    refine ⟨fun i _=>hq.2 i,?_⟩
    intro n hn _
    refine ⟨⟨?_,?_⟩,?_⟩
    · apply le_of_not_gt
      intro hb
      let i:WTag w:=(⟨n,by omega⟩,false)
      have hh:=Wtest_eq J w δ R lam e₀ L hf a ω hA ha i
      apply hno
      refine Or.inl ⟨i,?_⟩
      rw [hh]
      exact hb
    · apply le_of_not_gt
      intro hb
      let i:WTag w:=(⟨n,by omega⟩,true)
      have hh:=Wtest_eq J w δ R lam e₀ L hf a ω hA ha i
      apply hno
      refine Or.inl ⟨i,?_⟩
      rw [hh]
      exact hb
    · intro hn' t ht b hb
      apply le_of_not_gt
      intro hbad
      let i:HTag w:=(⟨n,hn'⟩,(t,b))
      have hh:=Htest_eq J w δ R lam e₀ L hf a ω ha i
      apply hno
      refine Or.inr ⟨i,ht,hb,?_⟩
      rw [hh]
      exact hbad

#print axioms Wtest_eq
#print axioms Htest_eq
#print axioms passed_iff_no_report
end
end DotJac20261227.DayThinReportBridge231
