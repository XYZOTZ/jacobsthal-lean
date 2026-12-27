
import DotJac20261227.DayActualCRTGroup1953
import DotJac20261227.DayRichLineFull1953
import DotJac20261227.DayActualSlopeRarity1955

namespace DotJac20261227.Day1953RichReportClosure
open Finset Filter Real
open scoped BigOperators Classical Topology
open OAI.Erdos970 OAI.Erdos970.ErdosInverseStructured OAI.Erdos970.ErdosRichLine OAI.Erdos970.ErdosConvexGraph
open DotJac20261227.DayActualCRTGroup1953 DotJac20261227.DayActualSlopeRarity1955
open DotJac20261227.Eq1946ActualSchemeFinite DotJac20261227.Eq1946ActualSchemeBudget
open DotJac20261227.Eq1946ActualSchemeReport DotJac20261227.Eq1946SmallClassApproxDraft
open DotJac20261227.Eq1946SmallSourceMeasureGlueDraft DotJac20261227.Eq1946SmallLiteralSource
open DotJac20261227.Eq1939SourceVariance
open DotJac20261227.DayCanonicalActualRetention230 (cutoffBeta)
open OAI.Erdos970.ErdosVarianceSmallModel
noncomputable section
set_option maxHeartbeats 5000000

/-- The whole contradiction at (1953), given true source geometry
and the actual common qualified report count. The group, rare slope
set and rich vertices are constructed, not assumed. -/
theorem actual_report_contradiction {δ lam : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hlam : lam≤3/2) :
    ∀ᶠ w : ℝ in atTop, ∀ (R0 : ℝ) (J : ℕ) (e₀ : Bool),0<J →
      (4:ℝ)/5*w^δ≤R0 →
      R0-lam*Real.log w-1≤Real.log J/Real.log w →
      (if e₀ then 2*cutoffBeta w δ≤R0 else cutoffBeta w δ≤R0) →
      ∀ (L : Fin (height w)→Finset ℕ) (hL : ∀i,L i⊆testP w δ),
      (∀ (i : Fin (height w)) (z : ℤ), ∑t∈(L i).filter (fun t=>⌊Real.log (x w t)⌋=z),Δ w t/(t:ℝ)≤3) →
      ∀ (hf : ∀t:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L t))⌋ ∧
        ⌊Real.log (x w (value L t))⌋≤(⌈Real.log w⌉₊:ℤ)),
      ∀ (P Q : Finset ℕ) (a : ℕ→ℤ) (b : ℕ→ℤ) (slope : ℕ→ℕ→ℕ)
        (report : ℕ→ℕ→Prop) (R S α : ℝ),0<P.card→0<Q.card→
        (∀p∈P,p.Prime) →
        (∀p∈P,(exp w)^α≤(p:ℝ)) →
        (∀p∈P,R≤(p:ℝ) ∧ (p:ℝ)≤2*R ∧ 0≤log (p:ℝ) ∧ log (p:ℝ)≤2*w) →
        (∀p∈P,w/(10^5*(log w)^2)≤log (p:ℝ)) →
        w^200≤R→R≤exp (w/100)→exp ((19/10:ℝ)*w)≤S→S≤exp ((21/10:ℝ)*w) →
        2≤(groupScale w)^2→(groupScale w)^4≤exp (w/100) →
        0<α→3/α≤w^4→128≤log R→R/w^22≤(P.card:ℝ)→(P.card:ℝ)≤R/w^19 →
        S*exp (-(2323:ℝ)*(log w)^2)≤(Q.card:ℝ) →
        (∀q∈Q,InSquare S (point b q)) →
        (∀q∈Q,∀t∈q.primeFactors,(b q:ZMod t)=(a t:ZMod t)) →
        (∀q∈Q,∀t∈testPrimes (smallPrimes w) (value L),q.Coprime t) →
        (∀p∈P,∀t∈testPrimes (smallPrimes w) (value L),p.Coprime t) →
        (∀p∈P,∀q∈Q,report p q →
          Nonstructured P a S R (groupScale w) (DayRichLineFull1953.threshold w) p q ∧
          (b q:ZMod p)=(a p:ZMod p)-(slope p q:ZMod p)*(q:ZMod p) ∧
          slope p q∈actualReportSlopes w δ R0 lam J e₀ L hL hf p q (b q) a) →
        (P.card:ℝ)*(Q.card:ℝ)/(4*w^66)≤∑q∈Q,(degree P report q:ℝ) → False := by
  filter_upwards [actual_group_1953,actual_report_1955 hδ hδ' hlam,true_scheme_modulus hδ hδ',
    eventually_ge_atTop (2000:ℝ)] with w hgroup hslope hmod hw
  intro R0 J e₀ hJ hR0 hJlog hBeta L hL hQalloc hf P Q a b slope report R S α hpQ hqQ hprime hPlarge hpR hplog hRlo hRhi hSlo hShi hZ2 hZ4 hα hαlo hRlog hnlo hnhi hcount hbox hclass hqc hpc hreport hmean
  let A := smallPrimes w
  let v := value L
  let M := (pop A v).card
  have hA : ∀t∈A,t.Prime := fun t ht=>(small_primes_actual w t ht).1
  have hvP : ∀i,(v i).Prime := support_prime L w δ hL
  have hvinj := value_injective L
  have hdis := small_large_disjoint L w δ hL
  have hM : 0<M := population_pos A hA v (fun i=>(hvP i).pos)
  let _ : NeZero M := ⟨hM.ne'⟩
  have hprod : selectedT0 A v 0*selectedT1 A v 0=∏t∈testPrimes A v,t := by
    unfold selectedT0 selectedT1 part0 part1
    rw [Finset.prod_filter_mul_prod_filter_not]
  have hMlog : log (M:ℝ)≤55*w/(log w)^10 := by
    unfold M
    rw [pop_modulus A v hvinj hdis,←hprod]
    exact hmod L hL hQalloc 0
  have hS : 0<S := (exp_pos _).trans_le hSlo
  obtain ⟨qRef,hRef,X,hXQ,hX,hinj,hRich⟩ :=
    hgroup P Q M b report S hpQ hqQ hS hMlog hcount hmean
  let T := fun p=> (actualReportSlopes w δ R0 lam J e₀ L hL hf p qRef (b qRef) a).image (fun k : ℕ=>(k:ℤ))
  have hT : ∀p∈P,((T p).card:ℝ)≤(p:ℝ)/w^410 := by
    intro p hp
    unfold T
    rw [card_image_of_injective _ (by intro x y h;change (x:ℤ)=(y:ℤ) at h;exact_mod_cast h)]
    exact hslope R0 J e₀ hJ hR0 hJlog hBeta L hL hQalloc hf p qRef (b qRef) a (hprime p hp).pos (hplog p hp) (hqc qRef hRef)
  have hRich' : ∀x∈X,DayRichLineFull1953.richness w*(P.card:ℝ)≤
      ((nonstructuredPrimes P a T S R (groupScale w) (DayRichLineFull1953.threshold w) x).card:ℝ) := by
    intro x hx
    obtain ⟨q,hq,rfl,hkey,hdegree⟩:=hRich x hx
    have hc : degree P report q≤(nonstructuredPrimes P a T S R (groupScale w) (DayRichLineFull1953.threshold w) (point b q)).card := by
      unfold degree nonstructuredPrimes
      apply card_le_card
      intro p hp
      obtain ⟨hp,hrep⟩:=mem_filter.mp hp
      obtain ⟨hnon,hcong,hreport⟩:=hreport p hp q hq hrep
      have hfr := decoder_frozen A hA v hvP M b q qRef p (slope p q) a
        (fun t ht=>modulus_divides A v hvinj hdis t ht) hkey
        (fun t ht=>(hpc p hp t ht).mul_left (hqc q hq t ht))
        (fun t ht=>(hpc p hp t ht).mul_left (hqc qRef hRef t ht))
      have hsRef : slope p q∈actualReportSlopes w δ R0 lam J e₀ L hL hf p qRef (b qRef) a := by
        unfold actualReportSlopes at hreport ⊢
        have hm := mem_filter.mp hreport
        refine mem_filter.mpr ⟨hm.1,?_⟩
        change allTestFails w δ R0 lam J e₀ L hf (literalDecoder A hA v hvP p qRef (slope p q) (b qRef) a)
        rw [←hfr]
        exact hm.2
      refine mem_filter.mpr ⟨hp,?_,?_⟩
      · refine ⟨(slope p q:ℤ),mem_image.mpr ⟨slope p q,hsRef,rfl⟩,?_⟩
        simpa only [point,Int.cast_natCast] using hcong
      · simpa only [point,Int.toNat_natCast] using hnon
    exact hdegree.trans (by exact_mod_cast hc)
  apply DayRichLineFull1953.actual_no_rich_nonstructured (by linarith) hw hRlo hRhi hSlo hShi
    (exp_pos _) hZ2 hZ4 hα hαlo P hprime hPlarge hpR hRlog hnlo hnhi a T hT X ?_ hinj hX ?_ hRich'
  · intro x hx
    obtain ⟨q,hq,rfl⟩:=mem_image.mp (hXQ hx)
    exact hbox q hq
  · intro x hx
    obtain ⟨q,hq,rfl⟩:=mem_image.mp (hXQ hx)
    simpa only [point,Int.toNat_natCast] using hclass q hq

end
end DotJac20261227.Day1953RichReportClosure

