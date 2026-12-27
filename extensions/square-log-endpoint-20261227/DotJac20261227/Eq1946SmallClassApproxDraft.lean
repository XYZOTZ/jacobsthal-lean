import DotJac20261227.Eq1946SmallUnified
import DotJac20261227.Eq1946SmallDecoder
import DotJac20261227.Eq1946UniformClass

/-!
DRAFT, 2026-12-27, NOT COMPILED.  It joins the individually accepted
Eq1946SmallUnified, Eq1946SmallDecoder, Eq1946SmallPushMass and
Eq1946UniformClass. No proof, axiom or event-measure assumption is supplied
as an input. The remaining scalar height hypotheses are the explicit
arithmetic sizes from 176.4. The bridge from actual prime p to this
positive measure, including Brun--Titchmarsh, is deliberately separate.

Jtest counts tested j slots of 173--175; Jm counts integer points in the
signed m interval of 176.4. These are not the same length.
-/
namespace DotJac20261227.Eq1946SmallClassApproxDraft
open Finset
open DotJac20261227.Eq1946SmallUnified DotJac20261227.Eq1946SmallDecoder
open DotJac20261227.Eq1946SmallPushMass DotJac20261227.Eq1946SmallPushforward
open DotJac20261227.Eq1946SmallRealRows DotJac20261227.Eq1946SmallFullLaw
open DotJac20261227.Eq1946ActualRelative DotJac20261227.Eq1946RelativeMoments
open DotJac20261227.Eq1946CentralSource DotJac20261227.Eq1946UniformClass
open DotJac20261227.Eq1939SourceVariance DotJac20261227.Eq1941ActualColumn
open JacobsthalQueue.ColumnJointMoments JacobsthalQueue.ColumnExpectation
open scoped BigOperators Classical
noncomputable section

variable {I : Type*} [Fintype I] [LinearOrder I]

def testPrimes (A : Finset ℕ) (q : I→ℕ) : Finset ℕ :=
  A∪(univ.image q)

def part0 (A : Finset ℕ) (q : I→ℕ) (H : ℕ) : Finset ℕ :=
  (testPrimes A q).filter (fun t=>t∣H)

def part1 (A : Finset ℕ) (q : I→ℕ) (H : ℕ) : Finset ℕ :=
  (testPrimes A q).filter (fun t=>¬t∣H)

def mRows (Jm H : ℕ) (M : ℤ) : Finset ℕ :=
  (range Jm).filter (fun n=>(M+(n:ℤ)).natAbs.Coprime H)

def kRows (T0 : Finset ℕ) : Finset ℕ := range (∏t∈T0,t)

def sourceDecoder {U : Type*}
    (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : I→ℕ) (hq : ∀i,0<q i)
    (H : ℕ) (M : ℤ) (b0 b1 : ∀t:ℕ,ZMod t)
    (p0 : U→ℕ→∀t:ℕ,(ZMod t)ˣ) (u1 : U→∀t:ℕ,(ZMod t)ˣ) (h1 : ∀t:ℕ,(ZMod t)ˣ)
    (s : U×(ℕ×ℕ)) : Ω A q :=
  decoder A hA q hq H M b0 b1 (p0 s.1 s.2.1) (u1 s.1) h1 s.2.1 s.2.2

/-- The source positive measure, not presumed normalized: one equal mass
H/(Jm*phi(H)*|choices|*T0) on every genuine triple (choice,n,k) with
gcd(M+n,H)=1, pushed into the literal Ω. In 176.4 choices are the units
mod T1. The unit families are the actual reductions in (1959), not a
hypothesis of their independence (the proof allows arbitrary such families). -/
def sourceNu {U : Type*} [DecidableEq U]
    (choices : Finset U) (A : Finset ℕ) (hA : ∀t∈A,t.Prime)
    (q : I→ℕ) (hq : ∀i,0<q i)
    (Jm H : ℕ) (M : ℤ) (b0 b1 : ∀t:ℕ,ZMod t)
    (p0 : U→ℕ→∀t:ℕ,(ZMod t)ˣ) (u1 : U→∀t:ℕ,(ZMod t)ˣ) (h1 : ∀t:ℕ,(ZMod t)ˣ)
    : Ω A q→ℝ := by
  classical
  exact pushMass (samples choices (mRows Jm H M) (kRows (part0 A q H)))
    (fun _=>((H:ℝ)/((Jm:ℝ)*H.totient))/
      ((choices.card:ℝ)*(kRows (part0 A q H)).card))
    (sourceDecoder A hA q hq H M b0 b1 p0 u1 h1)

omit [LinearOrder I] in
theorem sourceNu_nonneg {U : Type*} [DecidableEq U]
    (choices : Finset U) (A : Finset ℕ) (hA : ∀t∈A,t.Prime)
    (q : I→ℕ) (hq : ∀i,0<q i)
    (Jm H : ℕ) (M : ℤ) (b0 b1 : ∀t:ℕ,ZMod t)
    (p0 : U→ℕ→∀t:ℕ,(ZMod t)ˣ) (u1 : U→∀t:ℕ,(ZMod t)ˣ) (h1 : ∀t:ℕ,(ZMod t)ˣ)
    (ω : Ω A q) :
    0 ≤ sourceNu choices A hA q hq Jm H M b0 b1 p0 u1 h1 ω := by
  classical
  unfold sourceNu pushMass
  apply sum_nonneg
  intro s _
  split_ifs <;> positivity

omit [LinearOrder I] in
theorem test_prime (A : Finset ℕ) (q : I→ℕ) (hA : ∀t∈A,t.Prime)
    (hqP : ∀i,(q i).Prime) (t : ℕ) (ht : t∈testPrimes A q) : t.Prime := by
  rcases mem_union.mp ht with ha|hb
  · exact hA t ha
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact hqP i

omit [Fintype I] [LinearOrder I] in
/-- One selected big modulus has log at most Dv. The event fixes at most
K positions, K≤cBudget v². This proves the exact B1 CRT scale premise
rather than assuming a bound for the event probability. -/
theorem crt_log_budget (q : I→ℕ) (hqP : ∀i,(q i).Prime)
    (C : Finset I) (H K : ℕ) (v D cBudget : ℝ)
    (hv : 0≤v) (hD : 0≤D)
    (hC : C.card≤K) (hK : (K:ℝ)≤cBudget*v^2)
    (hqlog : ∀ i,Real.log (q i:ℝ)≤D*v) :
    Real.log (∏t∈(C.image q).filter (fun t=>¬t∣H),(t:ℝ))≤cBudget*D*v^3 := by
  let B1 := (C.image q).filter (fun t=>¬t∣H)
  have hB1p (t : ℕ) (ht : t∈B1) : t.Prime := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_filter.mp ht).1
    exact hqP i
  have hB1c : B1.card≤K :=
    ((card_le_card (filter_subset _ _)).trans card_image_le).trans hC
  have hB1cr : (B1.card:ℝ)≤cBudget*v^2 :=
    (show (B1.card:ℝ)≤K from by exact_mod_cast hB1c).trans hK
  change Real.log (∏t∈B1,(t:ℝ))≤_
  rw [Real.log_prod (fun t ht=>by exact_mod_cast (hB1p t ht).ne_zero)]
  calc
    _ ≤ ∑ _t∈B1,D*v := by
      apply sum_le_sum
      intro t ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_filter.mp ht).1
      exact hqlog i
    _ = (B1.card:ℝ)*(D*v) := by simp [nsmul_eq_mul]
    _ ≤ (cBudget*v^2)*(D*v) := mul_le_mul_of_nonneg_right hB1cr (mul_nonneg hD hv)
    _ = _ := by ring

/-- Exact equality of independent products before/after the H-divisibility
split, followed by the independently verified model_reference. -/
theorem split_reference (A X : Finset ℕ) (hA : ∀t∈A,t.Prime) (Jtest : ℕ)
    (hX : X⊆range Jtest) (q : I→ℕ) (hq : ∀i,0<q i) (hqinj : Function.Injective q)
    (C : Finset I) (fix : ∀i,Fin (q i)) (H : ℕ) :
    independentPart ((C.image q).filter (fun t=>¬t∣H)) (A.filter (fun t=>¬t∣H)) (X.image Int.ofNat) *
    independentPart ((C.image q).filter (fun t=>t∣H)) (A.filter (fun t=>t∣H)) (X.image Int.ofNat) =
      massEvent (pop A q) (uniform A q) (classEvent Jtest A q X C fix) := by
  classical
  let B := C.image q
  let B0 := B.filter (fun t=>t∣H)
  let B1 := B.filter (fun t=>¬t∣H)
  let S0 := A.filter (fun t=>t∣H)
  let S1 := A.filter (fun t=>¬t∣H)
  let P := X.image Int.ofNat
  have hb : (∏t∈B0,(t:ℝ)⁻¹)*(∏t∈B1,(t:ℝ)⁻¹)=∏t∈B,(t:ℝ)⁻¹ := by
    exact Finset.prod_filter_mul_prod_filter_not B (fun t=>t∣H) (fun t=>(t:ℝ)⁻¹)
  have hs : (∏t∈S0,(1-actualDensity P t))*(∏t∈S1,(1-actualDensity P t))=
      ∏t∈A,(1-actualDensity P t) := by
    exact Finset.prod_filter_mul_prod_filter_not A (fun t=>t∣H) (fun t=>1-actualDensity P t)
  have hbig : (∏t∈B,(t:ℝ)⁻¹)=∏i∈C,(q i:ℝ)⁻¹ := by
    unfold B
    rw [Finset.prod_image]
    exact fun i _ j _ he=>hqinj he
  have hsmall : (∏t∈A,(1-actualDensity P t)) =
      ∏t∈A,(1-((X.image (fun j=>j%t)).card:ℝ)/t) := by
    apply prod_congr rfl
    intro t ht
    dsimp [actualDensity,P]
    have hh := actual_density_card X t (hA t ht).pos
    change (X.image (fun j=>j%t)).card = ((X.image Int.ofNat).image (fun j:ℤ=>(j:ZMod t))).card at hh
    rw [←hh]
  change independentPart B1 S1 P * independentPart B0 S0 P=_
  rw [model_reference Jtest A X hA hX q hq C fix]
  unfold independentPart
  calc
    _ = ((∏t∈B0,(t:ℝ)⁻¹)*(∏t∈B1,(t:ℝ)⁻¹))*
        ((∏t∈S0,(1-actualDensity P t))*(∏t∈S1,(1-actualDensity P t))) := by ring
    _ = _ := by rw [hb,hs,hbig,hsmall]; ring

/-- Exact source-event mass of ν. This is the *concrete* specialization
of the previous generic pushforward identity to the named Ω population.
No class-event mass comparison is an input. -/
theorem source_event_mass {U : Type*} [DecidableEq U]
    (choices : Finset U) (A : Finset ℕ) (hA : ∀t∈A,t.Prime)
    (q : I→ℕ) (hq : ∀i,0<q i)
    (Jtest Jm H : ℕ) (M : ℤ) (b0 b1 : ∀t:ℕ,ZMod t)
    (p0 : U→ℕ→∀t:ℕ,(ZMod t)ˣ) (u1 : U→∀t:ℕ,(ZMod t)ˣ) (h1 : ∀t:ℕ,(ZMod t)ˣ)
    (X : Finset ℕ) (hX : X⊆range Jtest) (C : Finset I)
    (fix : ∀i,Fin (q i)) (j : ℕ→ℤ) (hj : ∀i∈C,j (q i)=(fix i).val) :
    massEvent (pop A q) (sourceNu choices A hA q hq Jm H M b0 b1 p0 u1 h1)
      (classEvent Jtest A q X C fix) =
    (∑ a∈choices,∑ n∈actualEvent Jm H M ((C.image q).filter (fun t=>¬t∣H))
        (A.filter (fun t=>¬t∣H)) b1 (u1 a) h1 j (X.image Int.ofNat),
       ((H:ℝ)/((Jm:ℝ)*H.totient))*
       (((actualKEvent (part0 A q H) ((C.image q).filter (fun t=>t∣H))
          (A.filter (fun t=>t∣H)) b0 (p0 a n) j (X.image Int.ofNat)).card:ℝ)/
            (∏t∈part0 A q H,(t:ℝ))))/(choices.card:ℝ) := by
  classical
  let T0 := part0 A q H
  let B0 := (C.image q).filter (fun t=>t∣H)
  let B1 := (C.image q).filter (fun t=>¬t∣H)
  let S0 := A.filter (fun t=>t∣H)
  let S1 := A.filter (fun t=>¬t∣H)
  let P := X.image Int.ofNat
  let mSet := mRows Jm H M
  let kSet := kRows T0
  let R := fun a=>actualEvent Jm H M B1 S1 b1 (u1 a) h1 j P
  let L := fun a n=>actualKEvent T0 B0 S0 b0 (p0 a n) j P
  let f := sourceDecoder A hA q hq H M b0 b1 p0 u1 h1
  let E := classEvent Jtest A q X C fix
  let W := (H:ℝ)/((Jm:ℝ)*H.totient)
  have hf : ∀ s∈samples choices mSet kSet,f s∈pop A q := by
    intro s _
    simp [pop,assignments]
  have hR : ∀ a∈choices,R a⊆mSet := by
    intro a _ n hn
    have h := mem_filter.mp hn
    exact mem_filter.mpr ⟨h.1,h.2.1⟩
  have hL : ∀ a∈choices,∀ n∈R a,L a n⊆kSet := by
    intro a _ n _ k hk
    exact (mem_filter.mp hk).1
  have hE : ∀a∈choices,∀ n∈mSet,∀k∈kSet,E (f (a,(n,k)))↔ n∈R a ∧ k∈L a n := by
    intro a ha n hn k hk
    have h := concrete_preimage A hA q hq Jtest Jm H M T0 b0 b1
      (p0 a n) (u1 a) h1 n k X hX C fix j hj
    have hn0 : n∈range Jm := (mem_filter.mp hn).1
    have hn1 : (M+(n:ℤ)).natAbs.Coprime H := (mem_filter.mp hn).2
    have hk0 : k∈range (∏t∈T0,t) := hk
    change E (f (a,(n,k))) ↔ n∈R a ∧ k∈L a n
    exact ⟨fun he=>h.mp ⟨hn0,hn1,hk0,he⟩,fun he=>(h.mpr he).2.2.2⟩
  have hm :
      massEvent (pop A q) (sourceNu choices A hA q hq Jm H M b0 b1 p0 u1 h1) E =
      ∑ω∈pop A q,if E ω then pushMass (samples choices mSet kSet)
        (fun _=>W/((choices.card:ℝ)*kSet.card)) f ω else 0 := by
    unfold massEvent integ
    apply sum_congr rfl
    intro ω _
    by_cases he : E ω <;> simp [he,sourceNu,mSet,kSet,T0,W,f]
  rw [hm]
  have hs := source_mass_identity choices mSet kSet R L W (pop A q) f E hf hR hL hE
  simpa only [mSet,kSet,kRows,T0,W,R,L,P,B0,B1,S0,S1,f,E,card_range,Nat.cast_prod] using hs

/-- The final source-specific classApprox packaging. Each analytic-looking
premise below is an explicit scalar geometry bound from 176.4. All
probability comparison, event counting and Ω integration are conclusions.
No actual prime-p equidistribution is assumed. -/
theorem actual_source_classApprox {U : Type*} [DecidableEq U]
    (choices : Finset U) (hchoices : choices.Nonempty)
    (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : I→ℕ) (hqP : ∀i,(q i).Prime)
    (hqinj : Function.Injective q) (hcross : Disjoint A (univ.image q))
    (Jtest Jm H : ℕ) (hJm : 0<Jm) (hH : 0<H) (M : ℤ)
    (b0 b1 : ∀t:ℕ,ZMod t)
    (p0 : U→ℕ→∀t:ℕ,(ZMod t)ˣ) (u1 : U→∀t:ℕ,(ZMod t)ˣ) (h1 : ∀t:ℕ,(ZMod t)ˣ)
    (N : ℕ) (hN : 0<N) (hAN : ∀t∈A,t≤N)
    (v D cBudget : ℝ) (hD : 1≤D) (hcb : 0≤cBudget) (hv : 10000*(cBudget+1)≤v)
    (hNv : (N:ℝ)≤Real.exp v)
    (k : ℕ) (hklo : v^2≤k) (hkhi : ((2*k+1:ℕ):ℝ)≤4*v^2)
    (hJscale : D*v^5-21*v≤Real.log Jm)
    (hHscale : Real.log H≤Real.log Jm+cBudget*v)
    (K : ℕ) (hK : (K:ℝ)≤cBudget*v^2)
    (hqlog : ∀ i,Real.log (q i:ℝ)≤D*v) :
    classApprox Jtest A q
      (sourceNu choices A hA q (fun i=>(hqP i).pos) Jm H M b0 b1 p0 u1 h1)
      (uniform A q) K (Real.exp (-1000*v)) := by
  classical
  let hq : ∀i,0<q i := fun i=>(hqP i).pos
  intro X C hXcard hC fix
  by_cases hx : X⊆range Jtest
  · obtain ⟨j,hj⟩ := fixed_render q hqinj fix
    let T0 := part0 A q H
    let B0 := (C.image q).filter (fun t=>t∣H)
    let B1 := (C.image q).filter (fun t=>¬t∣H)
    let S0 := A.filter (fun t=>t∣H)
    let S1 := A.filter (fun t=>¬t∣H)
    let P := X.image Int.ofNat
    have hB0sub : B0⊆T0 := by
      intro t ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_filter.mp ht).1
      exact mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem q (mem_univ i)),
        (mem_filter.mp ht).2⟩
    have hS0sub : S0⊆T0 := by
      intro t ht
      exact mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
    have hBcross : Disjoint A (C.image q) :=
      hcross.mono_right (image_subset_image (subset_univ C))
    have hBS0 : Disjoint B0 S0 := by
      exact hBcross.symm.mono (filter_subset _ _) (filter_subset _ _)
    have hBS1 : Disjoint B1 S1 := by
      exact hBcross.symm.mono (filter_subset _ _) (filter_subset _ _)
    have hT0p : ∀ t∈T0,t.Prime := fun t ht=>test_prime A q hA hqP t (mem_filter.mp ht).1
    have hB1p : ∀ t∈B1,t.Prime := by
      intro t ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_filter.mp ht).1
      exact hqP i
    have hS1p : ∀t∈S1,t.Prime := fun t ht=>hA t (mem_filter.mp ht).1
    have hBH : Disjoint B1 H.primeFactors := by
      apply Finset.disjoint_left.mpr
      intro t ht hfac
      exact (mem_filter.mp ht).2 (Nat.dvd_of_mem_primeFactors hfac)
    have hSH : Disjoint S1 H.primeFactors := by
      apply Finset.disjoint_left.mpr
      intro t ht hfac
      exact (mem_filter.mp ht).2 (Nat.dvd_of_mem_primeFactors hfac)
    have hPcard : P.card≤2 := card_image_le.trans hXcard
    have hv0 : 0≤v := by linarith
    have hQ : Real.log (∏t∈B1,(t:ℝ))≤cBudget*D*v^3 :=
      crt_log_budget q hqP C H K v D cBudget hv0 (by linarith) hC hK hqlog
    have hRel := actual_joint_relative choices hchoices Jm H hJm hH M
      B1 S1 hB1p hS1p hBS1 hBH hSH b1 u1 h1 j P hPcard N hN
      (fun t ht=>hAN t (mem_filter.mp ht).1) v D cBudget hD hcb hv hNv k hklo hkhi
      hJscale hHscale hQ T0 B0 S0 hT0p hB0sub hS0sub hBS0 b0 p0 j
    have hm := source_event_mass choices A hA q hq Jtest Jm H M b0 b1 p0 u1 h1
      X hx C fix j (fun i _=>hj i)
    have hr := split_reference A X hA Jtest hx q hq hqinj C fix H
    rw [hm,←hr]
    exact hRel
  · have he (ω : Ω A q) : ¬ classEvent Jtest A q X C fix ω := by
      intro hh
      apply hx
      intro x hx'
      have hw := hh.1 x hx'
      rw [survivors_actual] at hw
      exact (mem_filter.mp hw).1
    rw [empty_event _ _ _ he,empty_event _ _ _ he]
    simp

end
end DotJac20261227.Eq1946SmallClassApproxDraft


