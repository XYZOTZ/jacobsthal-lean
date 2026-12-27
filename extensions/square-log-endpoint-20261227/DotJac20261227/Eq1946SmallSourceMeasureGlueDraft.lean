import DotJac20261227.Eq1946SmallPrimeDominationDraft

/-! DRAFT ONLY; NOT COMPILED. Identify the prime domination target with
the exact same sourceNu of SmallClassApproxDraft. This avoids an illicit
change from ceil-enclosed integer Jm to the older real modelLength. -/
namespace DotJac20261227.Eq1946SmallSourceMeasureGlueDraft
open Finset
open OAI.Erdos970.ErdosVarianceSmallModel
open DotJac20261227.Eq1946SmallClassApproxDraft
open DotJac20261227.Eq1946SmallPrimeBridgeDraft DotJac20261227.Eq1946SmallPrimeDominationDraft
open DotJac20261227.Eq1946SmallPushMass DotJac20261227.Eq1946SmallPushforward
open DotJac20261227.Eq1946ActualRelative DotJac20261227.Eq1946RelativeMoments
open DotJac20261227.Eq1939SourceVariance
open JacobsthalQueue.ColumnJointMoments
open scoped BigOperators Classical
noncomputable section

variable {I : Type*} [Fintype I] [LinearOrder I]

def selectedT0 (A : Finset ℕ) (q : I→ℕ) (H : ℕ) : ℕ := ∏t∈part0 A q H,t
def selectedT1 (A : Finset ℕ) (q : I→ℕ) (H : ℕ) : ℕ := ∏t∈part1 A q H,t

omit [LinearOrder I] in
theorem selected_moduli_pos (A : Finset ℕ) (q : I→ℕ) (hA : ∀t∈A,t.Prime)
    (hqP : ∀i,(q i).Prime) (H : ℕ) :
    0<selectedT0 A q H ∧ 0<selectedT1 A q H ∧
    selectedT0 A q H∣H ∧ (H*selectedT0 A q H).Coprime (selectedT1 A q H) := by
  have h := selected_moduli (testPrimes A q) (test_prime A q hA hqP) H
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

omit [LinearOrder I] in
/-- p's unit class is genuine because every test prime is below the
varying outer-bin prime. This is the needed finite source check. -/
theorem actual_T1_unit (A : Finset ℕ) (q : I→ℕ) (hA : ∀t∈A,t.Prime)
    (hqP : ∀i,(q i).Prime) (H : ℕ) (P : Finset ℕ) (hP : ∀p∈P,p.Prime)
    (hlarge : ∀p∈P,∀t∈part1 A q H,t<p) (p : goodPrimes P H) :
    p.val.Coprime (selectedT1 A q H) :=
  prime_coprime_selected (part1 A q H)
    (fun t ht=>test_prime A q hA hqP t (mem_filter.mp ht).1)
    p.val (hP _ (mem_filter.mp p.property).1) (hlarge _ (mem_filter.mp p.property).1)

/-- Exact identification of the two finite-model measures; no normalized
probability or class-event relation is an input. -/
theorem atom_mass_eq_sourceNu (A : Finset ℕ) (hA : ∀t∈A,t.Prime)
    (q : I→ℕ) (hq : ∀i,0<q i) (R xi : ℝ) (H : ℕ)
    [NeZero (selectedT1 A q H)] (C0 : ℤ)
    (b0 b1 : ∀t:ℕ,ZMod t)
    (p0 : (ZMod (selectedT1 A q H))ˣ→ℕ→∀t:ℕ,(ZMod t)ˣ)
    (u1 : (ZMod (selectedT1 A q H))ˣ→∀t:ℕ,(ZMod t)ˣ) (h1 : ∀t:ℕ,(ZMod t)ˣ)
    (E : Ω A q→Prop) :
    (∑_s∈(sourceSamples R xi H (selectedT0 A q H) (selectedT1 A q H) C0).filter
       (fun s=>E (sourceDecoder A hA q hq H (envelopeLeft R xi C0) b0 b1 p0 u1 h1 s)),
       atomWeightJ H (selectedT0 A q H) (selectedT1 A q H) (envelopeSize R xi H C0)) =
    massEvent (pop A q)
      (sourceNu (univ : Finset (ZMod (selectedT1 A q H))ˣ) A hA q hq
        (envelopeSize R xi H C0) H (envelopeLeft R xi C0) b0 b1 p0 u1 h1) E := by
  classical
  let T0 := selectedT0 A q H
  let T1 := selectedT1 A q H
  let Jm := envelopeSize R xi H C0
  let M := envelopeLeft R xi C0
  let choices : Finset (ZMod T1)ˣ := univ
  let V := sourceSamples R xi H T0 T1 C0
  let f := sourceDecoder A hA q hq H M b0 b1 p0 u1 h1
  let w := atomWeightJ H T0 T1 Jm
  have hcard : (choices.card:ℝ)=(T1.totient:ℝ) := by
    dsimp [choices]
    rw [ZMod.card_units_eq_totient]
  have hw : ((H:ℝ)/((Jm:ℝ)*H.totient))/
      ((choices.card:ℝ)*(kRows (part0 A q H)).card) = w := by
    rw [hcard]
    unfold kRows w atomWeightJ
    rw [card_range]
    change ((H:ℝ)/((Jm:ℝ)*H.totient))/((T1.totient:ℝ)*(T0:ℝ))=_
    ring
  have hν : sourceNu choices A hA q hq Jm H M b0 b1 p0 u1 h1 =
      pushMass V (fun _=>w) f := by
    unfold sourceNu
    rw [hw]; rfl
  have hf : ∀s∈V,f s∈pop A q := by
    intro s _
    simp [pop,JacobsthalQueue.ColumnExpectation.assignments]
  have hm : massEvent (pop A q) (pushMass V (fun _=>w) f) E =
      ∑ω∈pop A q,if E ω then pushMass V (fun _=>w) f ω else 0 := by
    unfold massEvent integ
    apply sum_congr rfl
    intro ω _
    by_cases he : E ω <;> simp [he]
  change (∑s∈V.filter (fun s=>E (f s)),w)=
     massEvent (pop A q) (sourceNu choices A hA q hq Jm H M b0 b1 p0 u1 h1) E
  rw [hν,hm,push_event _ _ _ _ _ hf,sum_filter]

/-- Concrete actual prime events are bounded by the *same* sourceNu as
the verified-in-pieces classApprox comparison. The remaining affine
unit-family parameters are to be instantiated by the literal 1959
reductions; no comparison to an imagined model is assumed. -/
theorem actual_Ω_event_domination (A : Finset ℕ) (hA : ∀t∈A,t.Prime)
    (q : I→ℕ) (hqP : ∀i,(q i).Prime)
    (P : Finset ℕ) (R xi : ℝ) (H : ℕ)
    [NeZero H] [NeZero (selectedT0 A q H)] [NeZero (selectedT1 A q H)] (C0 : ℤ)
    (hP : ∀p∈P,p.Prime) (hT1 : ∀p : goodPrimes P H,p.val.Coprime (selectedT1 A q H))
    (hR : 1<R) (hxi : 0<xi) (hxi1 : xi≤1) (hH : 0<H)
    (hC0 : Int.gcd C0 (H:ℤ)=1)
    (hbin : ∀p∈P,R<(p:ℝ) ∧ (p:ℝ)≤(1+xi)*R)
    (hHsmall : (H:ℝ)≤R^((4:ℝ)/5))
    (hMod : (selectedT0 A q H:ℝ)*(selectedT1 A q H:ℝ)≤R^((1:ℝ)/20))
    (hX : R^((19:ℝ)/20)≤primeWidth R xi (H:ℝ) (C0:ℝ))
    (hB : btThreshold≤R^((1:ℝ)/10))
    (hY : 2≤ modelLength R xi (H:ℝ) (C0:ℝ))
    (np c : ℝ) (hnp : 0<np) (hcpos : 0<c) (hNplow : c*xi*R/Real.log R≤np)
    (b0 b1 : ∀t:ℕ,ZMod t)
    (p0 : (ZMod (selectedT1 A q H))ˣ→ℕ→∀t:ℕ,(ZMod t)ˣ)
    (u1 : (ZMod (selectedT1 A q H))ˣ→∀t:ℕ,(ZMod t)ˣ) (h1 : ∀t:ℕ,(ZMod t)ˣ)
    (E : Ω A q→Prop) :
    (((univ : Finset (goodPrimes P H)).filter
       (fun p=>E (sourceDecoder A hA q (fun i=>(hqP i).pos) H
          (envelopeLeft R xi C0) b0 b1 p0 u1 h1
          (actualSample P R xi H (selectedT0 A q H) (selectedT1 A q H) C0 hP hT1 p)))).card:ℝ)/np ≤
      (4*btConstant/c)*massEvent (pop A q)
        (sourceNu (univ : Finset (ZMod (selectedT1 A q H))ˣ) A hA q (fun i=>(hqP i).pos)
          (envelopeSize R xi H C0) H (envelopeLeft R xi C0) b0 b1 p0 u1 h1) E := by
  classical
  let T0 := selectedT0 A q H
  let T1 := selectedT1 A q H
  have hq : ∀i,0<q i := fun i=>(hqP i).pos
  obtain ⟨hT0p,hT1p,hd,hc⟩ := selected_moduli_pos A q hA hqP H
  let f := sourceDecoder A hA q hq H (envelopeLeft R xi C0) b0 b1 p0 u1 h1
  have h := actual_prime_event_domination P R xi H T0 T1 C0 hP hT1
    hR hxi hxi1 hH hC0 hbin hd hc hHsmall hMod hX hB hY np c hnp hcpos hNplow
    (fun s=>E (f s))
  have hm := atom_mass_eq_sourceNu A hA q hq R xi H C0 b0 b1 p0 u1 h1 E
  rw [←hm]
  exact h

end
end DotJac20261227.Eq1946SmallSourceMeasureGlueDraft
