
import DotJac20261227.Day1953RichReportClosure
import DotJac20261227.DayCRTReportCount1953
import DotJac20261227.DayLiteralCommon1951
import DotJac20261227.DayLiteralParentReport1951

namespace DotJac20261227.DayFirstStructured1953
open Finset Filter Real
open scoped BigOperators Classical Topology
open OAI.Erdos970 OAI.Erdos970.ErdosInverseStructured OAI.Erdos970.ErdosConvexGraph
open OAI.Erdos970.ErdosInverseCells OAI.Erdos970.ErdosInverseHits
open DotJac20261227.DayActualCRTGroup1953 DotJac20261227.DayCRTReportCount1953
open DotJac20261227.Day1953RichReportClosure DotJac20261227.DaySchemeSelection1953
open DotJac20261227.DayLiteralParentReport1951 DotJac20261227.DayLiteralCommon1951
open DotJac20261227.DayActualSchemeMeasure231 DotJac20261227.DayThinLayer231
open DotJac20261227.DayThinPassing231 DotJac20261227.DayThinActualFamily231
open DotJac20261227.DayThinIntegrated231 DotJac20261227.DayThinReportBridge231
open DotJac20261227.Eq1946ActualSchemeFinite DotJac20261227.Eq1946ActualSchemeTests
open DotJac20261227.Eq1946ActualSchemeDetection DotJac20261227.Eq1946ActualSchemeMass
open DotJac20261227.Eq1946EffectiveSource DotJac20261227.Eq1946SmallClassApproxDraft
open DotJac20261227.Eq1939SourceVariance
open DotJac20261227.DayEarlyBadPrefix230 (μ)
open DotJac20261227.DayCanonicalActualRetention230 (cutoffBeta)
open OAI.Erdos970.ErdosVarianceSmallModel
noncomputable section
set_option maxHeartbeats 6000000

def pairWeight (z : ℕ×ℕ) : ℝ := 1/((z.1:ℝ)*(z.2:ℝ))

/-- Actual first half of Lemma 233. Given a true moving source box
and the original literal negative root deviation, the mass of
nonstructured violating choices is at most w^-6 of the whole box.
No common scheme, rare report distribution or rich point is assumed. -/
theorem first_structured_weight {δ lam : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (hlam : lam≤3/2) (hSlack : μ*lam<δ-δ^2/2) :
    ∀ᶠ w : ℝ in atTop, ∀ (R0 : ℝ) (J : ℕ) (e₀ : Bool),0<J →
      (4:ℝ)/5*w^δ≤R0 → R0≤2*w^δ*(log w)^2 →
      R0-lam*log w-1≤log J/log w →
      (if e₀ then 2*cutoffBeta w δ≤R0 else cutoffBeta w δ≤R0) →
      ∀ (P Q : Finset ℕ) (A : ℕ→ℕ) (R S α lo : ℝ),0<P.card→0<Q.card→0<lo →
        (∀p∈P,p.Prime) →
        (∀p∈P,(exp w)^α≤(p:ℝ)) →
        (∀p∈P,R≤(p:ℝ) ∧ (p:ℝ)≤2*R ∧ 0≤log (p:ℝ) ∧ log (p:ℝ)≤2*w) →
        (∀p∈P,w/(10^5*(log w)^2)≤log (p:ℝ)) →
        w^200≤R→R≤exp (w/100)→exp ((19/10:ℝ)*w)≤S→S≤exp ((21/10:ℝ)*w) →
        2≤(groupScale w)^2→(groupScale w)^4≤exp (w/100) →
        0<α→3/α≤w^4→128≤log R→R/w^22≤(P.card:ℝ)→(P.card:ℝ)≤R/w^19 →
        S*exp (-(2323:ℝ)*(log w)^2)≤(Q.card:ℝ) →
        (∀q∈Q,Squarefree q ∧ (q:ℝ)≤S) →
        (∀q∈Q,∀p∈P,q.Coprime p) →
        (∀p∈P,w^(w^δ)<(p:ℝ)) →
        (∀q∈Q,∀t∈q.primeFactors,w^(w^δ)<(t:ℝ)) →
        (∀z∈P ×ˢ Q,lo≤pairWeight z ∧ pairWeight z≤2*lo) →
        ∀ B : Finset (ℕ×ℕ), B⊆P ×ˢ Q →
          (∀z∈B,
            Nonstructured P (fun t=>(A t:ℤ)) S R (groupScale w) (DayRichLineFull1953.threshold w) z.1 z.2 ∧
            zList J w δ R0 (mass J (smallPrimes w)) e₀
              (fun t=>(literalResidues z.1 z.2 (parentK z.1 z.2 A) (cofactorHit z.2 A:ℤ) (fun r=>(A r:ℤ)) t:ℤ)) []/
                mass J (smallPrimes w)< -1/((w^δ)^2*(log w)^12)) →
          ∑z∈B,pairWeight z ≤ (1/w^6)*(∑z∈P ×ˢ Q,pairWeight z) := by
  filter_upwards [actual_report_contradiction hδ hδ' hlam,actual_parent_detection hδ hδ' hSlack,
    DayRates230.actual_sampling_rates hδ hδ',Real.tendsto_log_atTop.eventually_ge_atTop (6:ℝ),
    eventually_gt_atTop (1:ℝ)] with w hcontra hdet hrates hv hw
  intro R0 J e₀ hJ hR0 hR0hi hJlog hBeta P Q A R S α lo hPpos hQpos hlo hprime hPlarge hpR hplog
    hRlo hRhi hSlo hShi hZ2 hZ4 hα hαlo hRlog hnlo hnhi hcount hQsf hQP hPouter hQouter hweight B hBU hbad
  let a : ℕ→ℤ := fun t=>(A t:ℤ)
  let b : ℕ→ℤ := fun q=>(cofactorHit q A:ℤ)
  let slope : ℕ→ℕ→ℕ := fun p q=>parentK p q A
  have hw0 : 0<w:=zero_lt_one.trans hw
  by_contra! hweightBad
  have hcnt:=weight_count (P ×ˢ Q) B hBU pairWeight hlo (show 0≤1/w^6 by positivity) hweight hweightBad
  rw [card_product,Nat.cast_mul] at hcnt
  have hPp : 0<(P.card:ℝ) := by exact_mod_cast hPpos
  have hQp : 0<(Q.card:ℝ) := by exact_mod_cast hQpos
  have hBpos : 0<B.card := by
    have hpos : 0<(1/w^6)*(P.card:ℝ)*(Q.card:ℝ) := by positivity
    exact_mod_cast (show 0<(B.card:ℝ) by nlinarith only [hcnt,hpos])
  have hcard : (P.card:ℝ)*(Q.card:ℝ)/(2*w^6)≤(B.card:ℝ) := by
    have hh : (P.card:ℝ)*(Q.card:ℝ)/(2*w^6) = ((1/w^6)*((P.card:ℝ)*(Q.card:ℝ)))/2 := by ring
    rw [hh]
    linarith only [hcnt]
  let report : (ℕ×ℕ)→LayerSample w→Prop := fun z L =>
    parentReports w δ R0 lam J e₀ z.1 z.2 (slope z.1 z.2) (b z.2) a L
  have hBetaThin : if e₀ then 2*DayThinActualRetention230.cutoffBeta w δ≤R0
      else DayThinActualRetention230.cutoffBeta w δ≤R0 := by
    simpa only [cutoffBeta,DayThinActualRetention230.cutoffBeta] using hBeta
  have hdet' : ∀z∈B,1/w^60≤∑L∈(schemes w δ).filter (fun L=>qualifies w δ L∧report z L),schemeProb w δ L := by
    intro z hz
    have hzPQ:=mem_product.mp (hBU hz)
    let hp:=hprime z.1 hzPQ.1
    let _ : NeZero z.1 := ⟨hp.ne_zero⟩
    have hk : slope z.1 z.2<z.1 := by
      unfold slope
      rw [parentK_eq A hp (hQP z.2 hzPQ.2 z.1 hzPQ.1)]
      exact parentSlope_lt _ _ _ _ _
    exact hdet J R0 e₀ hJ hR0 hR0hi hBetaThin z.1 z.2 (slope z.1 z.2) (b z.2) a hk (hbad z hz).2
  have hΔ : ∀t∈testP w δ,1≤Δ w t := fun t ht=>(hrates t ht).2.2.2.2.2.1.le
  obtain ⟨L,hLmem,hqual,hmean⟩:=common_qualified_degree w hw0 P Q B hBU hBpos hcard (schemes w δ) (schemeProb w δ)
    (qualifies w δ) report (schemeProb_nonneg hΔ) (schemeProb_normalized w δ) hdet'
  have hf (t:Coord L):(-1:ℤ)≤⌊log (x w (value L t))⌋ ∧
      ⌊log (x w (value L t))⌋≤(⌈log w⌉₊:ℤ) :=
    floor_logx_bounds hw hδ'.le (value L t) (hrates _ (support_test L w δ hqual.1 t)).2.1 (hrates _ (support_test L w δ hqual.1 t)).2.2.1
  have hbox : ∀q∈Q,InSquare S (point b q) := by
    intro q hq
    have hs:=cofactorHit_spec q (hQsf q hq).1 A
    change (0≤(q:ℝ) ∧ (q:ℝ)≤S) ∧ (0≤(cofactorHit q A:ℝ) ∧ (cofactorHit q A:ℝ)≤S)
    exact ⟨⟨by positivity,(hQsf q hq).2⟩,⟨by positivity,(by exact_mod_cast hs.2.1 : (cofactorHit q A:ℝ)≤(q:ℝ)).trans (hQsf q hq).2⟩⟩
  have hclass : ∀q∈Q,∀t∈q.primeFactors,(b q:ZMod t)=(a t:ZMod t) := by
    intro q hq t ht
    have he : Nat.ModEq t (cofactorHit q A) (A t):=(cofactorHit_spec q (hQsf q hq).1 A).2.2 t ht
    simpa only [a,b,Int.cast_natCast] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  let A0:=smallPrimes w
  let v:=value L
  have hA0 : ∀t∈A0,t.Prime:=fun t ht=>(small_primes_actual w t ht).1
  have hvP : ∀i,(v i).Prime:=support_prime L w δ hqual.1
  have hInner:= (scheme_test_cutoff L w δ hw hv hδ hqual.1).1
  have hqcop : ∀q∈Q,∀t∈testPrimes A0 v,q.Coprime t := by
    intro q hq
    exact effective_source_test_coprime A0 hA0 v hvP q (hQsf q hq).1 (w^(w^δ)) (hQouter q hq) hInner
  have hpcop : ∀p∈P,∀t∈testPrimes A0 v,p.Coprime t := by
    intro p hp t ht
    apply (Nat.coprime_primes (hprime p hp) (test_prime A0 v hA0 hvP t ht)).mpr
    intro he
    have hlt := (hInner t ht).trans_lt (hPouter p hp)
    exact hlt.not_ge (by rw [←he])
  apply hcontra R0 J e₀ hJ hR0 hJlog hBeta L hqual.1 hqual.2 hf P Q a b slope
    (fun p q=>(p,q)∈B∧report (p,q) L) R S α hPpos hQpos hprime hPlarge hpR hplog
    hRlo hRhi hSlo hShi hZ2 hZ4 hα hαlo hRlog hnlo hnhi hcount hbox hclass hqcop hpcop ?_ hmean
  intro p hp q hq ⟨hB, hrep⟩
  let _ : NeZero p := ⟨(hprime p hp).ne_zero⟩
  have hStart := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (parent_start_mod_p p q (hQP q hq p hp) (A p) (cofactorHit q A))
  rw [←parentK_eq A (hprime p hp) (hQP q hq p hp)] at hStart
  push_cast at hStart
  have hcong : (b q:ZMod p)=(a p:ZMod p)-(slope p q:ZMod p)*(q:ZMod p) := by
    simp only [a,b,slope,Int.cast_natCast]
    linear_combination hStart
  exact ⟨(hbad (p,q) hB).1,hcong,
    (parentReports_iff w δ R0 lam J e₀ p q (slope p q) (b q) a L hqual.1 hf).mp hrep⟩

end
end DotJac20261227.DayFirstStructured1953

