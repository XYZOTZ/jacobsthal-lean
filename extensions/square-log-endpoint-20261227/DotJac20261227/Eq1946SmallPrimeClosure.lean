import DotJac20261227.Eq1946SmallSourceMeasureGlueDraft
import DotJac20261227.Eq1946SmallLiteralSource

/-! Actual (1959)–(1960)–(1946) source package. The measure is explicit,
nonnegative, relatively approximates every test class, and dominates
every finite event of literal forbidden positions of real primes. This
specifies actual moving finite populations rather than a fixed one. -/
namespace DotJac20261227.Eq1946SmallPrimeClosure
open Finset
open OAI.Erdos970.ErdosVarianceSmallModel
open DotJac20261227.Eq1946SmallClassApproxDraft
open DotJac20261227.Eq1946SmallPrimeBridgeDraft DotJac20261227.Eq1946SmallPrimeDominationDraft
open DotJac20261227.Eq1946SmallSourceMeasureGlueDraft DotJac20261227.Eq1946SmallLiteralSource
open DotJac20261227.Eq1946SmallUnits DotJac20261227.Eq1946SmallPushforward
open DotJac20261227.Eq1946ActualRelative DotJac20261227.Eq1946RelativeMoments
open DotJac20261227.Eq1946CentralSource DotJac20261227.Eq1939SourceVariance
open scoped BigOperators Classical
noncomputable section
variable {I : Type*} [Fintype I] [LinearOrder I]

/-- Both the genuine source class-approximation and actual prime event
bound use literally the same nonnegative finite source measure. The
moduli and choices do not require an independent-prime assumption. -/
theorem literal_actual_source (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : I→ℕ) (hqP : ∀i,(q i).Prime)
    (hqinj : Function.Injective q) (hcross : Disjoint A (univ.image q))
    (P : Finset ℕ) (R xi : ℝ) (H qProd qA qE Ds : ℕ) (C0 As b : ℤ) (a : ℕ→ℤ)
    (hP : ∀p∈P,p.Prime) (hR : 1<R) (hxi : 0<xi) (hxi1 : xi≤1)
    (hH : 0<H) (hC0 : Int.gcd C0 (H:ℤ)=1)
    (hbin : ∀p∈P,R<(p:ℝ) ∧ (p:ℝ)≤(1+xi)*R)
    (hq : qProd=qA*qE) (hHT : H=Ds*qE) (hC : C0*(qA:ℤ)=(Ds:ℤ)*b-As)
    (hqtest : ∀t∈testPrimes A q,qProd.Coprime t)
    (hOuter : ∀p∈P,∀t∈testPrimes A q,t<p)
    (hHsmall : (H:ℝ)≤R^((4:ℝ)/5))
    (hMod : (selectedT0 A q H:ℝ)*(selectedT1 A q H:ℝ)≤R^((1:ℝ)/20))
    (hX : R^((19:ℝ)/20)≤primeWidth R xi (H:ℝ) (C0:ℝ))
    (hB : btThreshold≤R^((1:ℝ)/10))
    (hY : 2≤ modelLength R xi (H:ℝ) (C0:ℝ))
    (np c : ℝ) (hnp : 0<np) (hcpos : 0<c) (hNplow : c*xi*R/Real.log R≤np)
    (Jtest N : ℕ) (hN : 0<N) (hAN : ∀t∈A,t≤N)
    (v D cBudget : ℝ) (hD : 1≤D) (hcb : 0≤cBudget) (hv : 10000*(cBudget+1)≤v)
    (hNv : (N:ℝ)≤Real.exp v)
    (k : ℕ) (hklo : v^2≤k) (hkhi : ((2*k+1:ℕ):ℝ)≤4*v^2)
    (hJscale : D*v^5-21*v≤Real.log (envelopeSize R xi H C0))
    (hHscale : Real.log H≤Real.log (envelopeSize R xi H C0)+cBudget*v)
    (K : ℕ) (hK : (K:ℝ)≤cBudget*v^2)
    (hqlog : ∀ i,Real.log (q i:ℝ)≤D*v) :
    ∃ ν : Ω A q→ℝ,
      (∀ω,0≤ν ω) ∧ classApprox Jtest A q ν (uniform A q) K (Real.exp (-1000*v)) ∧
      ∀ E : Ω A q→Prop,
        (((univ : Finset (goodPrimes P H)).filter
            (fun p=>E (literalDecoder A hA q hqP p.val qProd (primeK P H C0 hP p) b a))).card:ℝ)/np ≤
        (4*btConstant/c)*massEvent (pop A q) ν E := by
  classical
  let T0 := selectedT0 A q H
  let T1 := selectedT1 A q H
  obtain ⟨hT0p,hT1p,_,_⟩ := selected_moduli_pos A q hA hqP H
  let _ : NeZero H := ⟨hH.ne'⟩
  let _ : NeZero T0 := ⟨hT0p.ne'⟩
  let _ : NeZero T1 := ⟨hT1p.ne'⟩
  let Jm := envelopeSize R xi H C0
  let M := envelopeLeft R xi C0
  let choices : Finset (ZMod T1)ˣ := univ
  let b0 := canonicalBeta0 qProd b a
  let b1 := canonicalBeta1 Ds As a
  let p0 := sourceP0 H C0 hC0 M (U:=(ZMod T1)ˣ)
  let u1 := canonicalU1 T1 qA
  let h1 := canonicalH1 H
  let ν := sourceNu choices A hA q (fun i=>(hqP i).pos) Jm H M b0 b1 p0 u1 h1
  have hJm : 0<Jm := (integer_area R xi H C0 (by linarith) hxi hH hY).1
  have hcN : choices.Nonempty := ⟨1,mem_univ _⟩
  have hT1 : ∀p : goodPrimes P H,p.val.Coprime T1 :=
    actual_T1_unit A q hA hqP H P hP
      (fun p hp t ht=>hOuter p hp t (mem_filter.mp ht).1)
  refine ⟨ν,?_,?_,?_⟩
  · exact sourceNu_nonneg choices A hA q (fun i=>(hqP i).pos) Jm H M b0 b1 p0 u1 h1
  · exact actual_source_classApprox choices hcN A hA q hqP hqinj hcross Jtest Jm H hJm hH M b0 b1 p0 u1 h1
      N hN hAN v D cBudget hD hcb hv hNv k hklo hkhi hJscale hHscale K hK hqlog
  · intro E
    have hd := actual_Ω_event_domination A hA q hqP P R xi H C0 hP hT1 hR hxi hxi1 hH hC0 hbin
      hHsmall hMod hX hB hY np c hnp hcpos hNplow b0 b1 p0 u1 h1 E
    have he : ((univ : Finset (goodPrimes P H)).filter
       (fun p=>E (sourceDecoder A hA q (fun i=>(hqP i).pos) H M b0 b1 p0 u1 h1
          (actualSample P R xi H T0 T1 C0 hP hT1 p)))) =
        (univ : Finset (goodPrimes P H)).filter
       (fun p=>E (literalDecoder A hA q hqP p.val qProd (primeK P H C0 hP p) b a)) := by
      ext p
      simp only [mem_filter,mem_univ,true_and]
      have hh := literal_sourceDecoder_eq A hA q hqP P R xi H T0 T1 qProd qA qE Ds C0 As b a
        hP hT1 (by linarith) hxi.le hH hC0 hbin hq hHT hC rfl rfl hqtest hOuter p
      change E (sourceDecoder A hA q (fun i=>(hqP i).pos) H M b0 b1 p0 u1 h1
        (actualSample P R xi H T0 T1 C0 hP hT1 p)) ↔ _
      rw [hh]
    rw [he] at hd
    exact hd

/-- The actual selected primes inherit any proven weighted bad-event
bound with the explicit universal old BT multiplicative constant. -/
theorem literal_bad_of_mass_bound (α β : ℝ) (hα : 0≤α) (x y : ℝ)
    (hdom : x≤α*y) (hbad : y≤β) : x≤α*β :=
  hdom.trans (mul_le_mul_of_nonneg_left hbad hα)

end
end DotJac20261227.Eq1946SmallPrimeClosure
