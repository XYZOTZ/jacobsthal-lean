import DotJac20261227.Eq1946SmallPrimeBridgeDraft
import DotJac20261227.Eq1946SmallUnits

/-! Exact actual-prime source decoder. For the integer
b_q+q(k_0+pj), its literal forbidden-position label at every tested
prime agrees with the genuine (1959) conditional-coordinate decoder.
The only source-specific arithmetic premises are the rational defining
identities and coprimality/primality at the actual selected set. -/
namespace DotJac20261227.Eq1946SmallLiteralSource
open Finset
open OAI.Erdos970.ErdosVarianceSmallModel
open DotJac20261227.Eq1946SmallPrimeBridgeDraft
open DotJac20261227.Eq1946SmallClassApproxDraft
open DotJac20261227.Eq1946SmallUnits DotJac20261227.Eq1946SmallPushforward
open DotJac20261227.Eq1946ActualRelative
open scoped BigOperators Classical
noncomputable section

def literalLabel (p q k : ℕ) (b : ℤ) (a : ℕ→ℤ) (t : ℕ) : ZMod t :=
  (↑((natUnit (p*q) t)⁻¹):ZMod t)*((a t-(b+(q:ℤ)*(k:ℤ)):ℤ):ZMod t)

theorem unit_hit_iff {t : ℕ} (u : (ZMod t)ˣ) (z a : ZMod t) (j : ℤ) :
    (j:ZMod t)=(↑(u⁻¹):ZMod t)*(a-z) ↔ z+(u:ZMod t)*(j:ZMod t)=a := by
  constructor
  · intro hj
    rw [hj,←mul_assoc,Units.mul_inv,one_mul]
    ring
  · intro h
    have he := congrArg (fun x:ZMod t=>(↑(u⁻¹):ZMod t)*(x-z)) h
    rw [add_sub_cancel_left,←mul_assoc,Units.inv_mul,one_mul] at he
    exact he

theorem literal_label_eq (p q k t : ℕ) (b : ℤ) (a : ℕ→ℤ) (j : ℤ)
    (h : (p*q).Coprime t) :
    (j:ZMod t)=literalLabel p q k b a t ↔
      ((b+(q:ℤ)*((k:ℤ)+(p:ℤ)*j):ℤ):ZMod t)=(a t:ZMod t) := by
  unfold literalLabel
  push_cast
  have hEq := unit_hit_iff (natUnit (p*q) t)
    ((b:ZMod t)+(q:ZMod t)*(k:ZMod t)) (a t:ZMod t) j
  rw [natUnit_coe (p*q) t h,Nat.cast_mul] at hEq
  have he : (b:ZMod t)+(q:ZMod t)*(k:ZMod t)+(p:ZMod t)*(q:ZMod t)*(j:ZMod t)=
      (b:ZMod t)+(q:ZMod t)*((k:ZMod t)+(p:ZMod t)*(j:ZMod t)) := by ring
  rw [he] at hEq
  exact hEq

def sourceP0 (H : ℕ) (C0 : ℤ) (hC0 : Int.gcd C0 (H:ℤ)=1)
    (M : ℤ) {U : Type*} (_choice : U) (n t : ℕ) : (ZMod t)ˣ :=
  conditionalP0 H C0 (signedC0_coprime C0 H hC0) M n t

/-- Every individual actual (1959) test on the source triple equals the
literal integer hit, at all t in the selected T0/T1 split.
The actual source triple uses the true primeM and primeK, not an
abstract m/k witness. -/
theorem actual_sample_label_hits (P : Finset ℕ) (R xi : ℝ) (H T0 T1 qProd qA qE Ds : ℕ)
    [NeZero T0] [NeZero T1] (C0 As b : ℤ) (a : ℕ→ℤ)
    (hP : ∀p∈P,p.Prime) (hT1 : ∀p : goodPrimes P H,p.val.Coprime T1)
    (hR : 0<R) (hxi : 0≤xi) (hH : 0<H) (hC0 : Int.gcd C0 (H:ℤ)=1)
    (hbin : ∀p∈P,R<(p:ℝ) ∧ (p:ℝ)≤(1+xi)*R)
    (hq : qProd=qA*qE) (hHT : H=Ds*qE)
    (hC : C0*(qA:ℤ)=(Ds:ℤ)*b-As)
    (p : goodPrimes P H) (t : ℕ) (ht : t.Prime)
    (hactive : (t∣H ∧ t∣T0) ∨ (¬t∣H ∧ t∣T1))
    (hqt : qProd.Coprime t) (j : ℤ) :
    let s := actualSample P R xi H T0 T1 C0 hP hT1 p
    let M := envelopeLeft R xi C0
    (j:ZMod t)=residue H M (canonicalBeta0 qProd b a) (canonicalBeta1 Ds As a)
      (sourceP0 H C0 hC0 M s.1 s.2.1) (canonicalU1 T1 qA s.1) (canonicalH1 H)
      s.2.1 s.2.2 t ↔
    ((b+(qProd:ℤ)*((primeK P H C0 hP p:ℤ)+(p.val:ℤ)*j):ℤ):ZMod t)=(a t:ZMod t) := by
  dsimp only
  let s := actualSample P R xi H T0 T1 C0 hP hT1 p
  let M := envelopeLeft R xi C0
  let n := s.2.1
  let k := primeK P H C0 hP p
  have hrec := actualSample_recover_m P R xi H C0 hP hR hxi hH hbin p
  have hmEq : primeM P H C0 hP p=M+(n:ℤ) := hrec.2
  have hm : (M+(n:ℤ)).natAbs.Coprime H := by
    rw [←hmEq]
    exact primeM_coprime P H C0 hP hC0 p
  have heq : (p.val:ℤ)*(M+(n:ℤ))=C0+(H:ℤ)*(k:ℤ) := by
    rw [←hmEq]
    exact primeMK_identity P H C0 hP p
  have hk : s.2.2=(k:ZMod T0).val := rfl
  have hp1 : (p.val:ZMod T1)=(s.1:ZMod T1) := by
    simp only [s,actualSample,ZMod.coe_unitOfCoprime]
  change (j:ZMod t)=residue H M (canonicalBeta0 qProd b a) (canonicalBeta1 Ds As a)
      (sourceP0 H C0 hC0 M s.1 n) (canonicalU1 T1 qA s.1) (canonicalH1 H) n s.2.2 t ↔_
  rcases hactive with ⟨htH,ht0⟩|⟨htH,ht1⟩
  · rw [residue,ite_eq_left htH,hk]
    exact first_test_actual H T0 qProd C0 (signedC0_coprime C0 H hC0)
      M b a n t p.val k j htH ht0 hm hqt heq
  · rw [residue,ite_eq_right htH]
    have hHC : H.Coprime t := (ht.coprime_iff_not_dvd.mpr htH).symm
    have hDs : Ds.Coprime t := hHC.of_dvd_left (by
      rw [hHT]
      exact dvd_mul_right Ds qE)
    have hqa : qA.Coprime t := hqt.of_dvd_left (by rw [hq]; exact dvd_mul_right qA qE)
    exact second_test_actual H T1 qProd qA qE Ds C0 As M b a s.1 n t p.val k j
      ht1 hp1 hqa hHC hDs hq hHT hC heq

variable {I : Type*} [Fintype I] [LinearOrder I]

def literalFin (p q k t : ℕ) (b : ℤ) (a : ℕ→ℤ) (ht : 0<t) : Fin t :=
  let _ : NeZero t := ⟨ht.ne'⟩
  ⟨(literalLabel p q k b a t).val,ZMod.val_lt _⟩

def literalDecoder (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : I→ℕ) (hqP : ∀i,(q i).Prime)
    (p qProd k : ℕ) (b : ℤ) (a : ℕ→ℤ) : Ω A q :=
  (fun t=>literalFin p qProd k t.val b a (hA t.val t.property).pos,
    fun i=>literalFin p qProd k (q i) b a (hqP i).pos)

omit [LinearOrder I] in
/-- The actual Ω coordinate tuple picked by the old prime source is
*exactly* the original input's forbidden labels. T0 and T1 are the
products over the genuine selected test-prime partition. -/
theorem literal_sourceDecoder_eq (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : I→ℕ) (hqP : ∀i,(q i).Prime)
    (P : Finset ℕ) (R xi : ℝ) (H T0 T1 qProd qA qE Ds : ℕ)
    [NeZero T0] [NeZero T1] (C0 As b : ℤ) (a : ℕ→ℤ)
    (hP : ∀p∈P,p.Prime) (hT1 : ∀p : goodPrimes P H,p.val.Coprime T1)
    (hR : 0<R) (hxi : 0≤xi) (hH : 0<H) (hC0 : Int.gcd C0 (H:ℤ)=1)
    (hbin : ∀p∈P,R<(p:ℝ) ∧ (p:ℝ)≤(1+xi)*R)
    (hq : qProd=qA*qE) (hHT : H=Ds*qE)
    (hC : C0*(qA:ℤ)=(Ds:ℤ)*b-As)
    (hT0eq : T0=∏t∈part0 A q H,t)
    (hT1eq : T1=∏t∈part1 A q H,t)
    (hqtest : ∀t∈testPrimes A q,qProd.Coprime t)
    (hOuter : ∀p∈P,∀t∈testPrimes A q,t<p) (p : goodPrimes P H) :
    sourceDecoder A hA q (fun i=>(hqP i).pos) H (envelopeLeft R xi C0)
      (canonicalBeta0 qProd b a) (canonicalBeta1 Ds As a)
      (sourceP0 H C0 hC0 (envelopeLeft R xi C0)) (canonicalU1 T1 qA) (canonicalH1 H)
      (actualSample P R xi H T0 T1 C0 hP hT1 p) =
    literalDecoder A hA q hqP p.val qProd (primeK P H C0 hP p) b a := by
  let s := actualSample P R xi H T0 T1 C0 hP hT1 p
  let M := envelopeLeft R xi C0
  let k := primeK P H C0 hP p
  have hlabel (t : ℕ) (ht : t∈testPrimes A q) :
      residue H M (canonicalBeta0 qProd b a) (canonicalBeta1 Ds As a)
        (sourceP0 H C0 hC0 M s.1 s.2.1) (canonicalU1 T1 qA s.1) (canonicalH1 H)
        s.2.1 s.2.2 t = literalLabel p.val qProd k b a t := by
    have htP := test_prime A q hA hqP t ht
    let _ : NeZero t := ⟨htP.ne_zero⟩
    have hactive : (t∣H ∧ t∣T0) ∨ (¬t∣H ∧ t∣T1) := by
      by_cases hh : t∣H
      · left
        refine ⟨hh,?_⟩
        rw [hT0eq]
        exact dvd_prod_of_mem id (mem_filter.mpr ⟨ht,hh⟩)
      · right
        refine ⟨hh,?_⟩
        rw [hT1eq]
        exact dvd_prod_of_mem id (mem_filter.mpr ⟨ht,hh⟩)
    have hpc : p.val.Coprime t := by
      apply (Nat.coprime_primes (hP _ (mem_filter.mp p.property).1) htP).mpr
      exact fun he=>(hOuter _ (mem_filter.mp p.property).1 t ht).ne he.symm
    have hpcq : (p.val*qProd).Coprime t := hpc.mul_left (hqtest t ht)
    let l := literalLabel p.val qProd k b a t
    let j : ℤ := l.val
    have hj : (j:ZMod t)=l := by
      dsimp [j]
      rw [Int.cast_natCast,ZMod.natCast_zmod_val]
    have hhit := (literal_label_eq p.val qProd k t b a j hpcq).mp hj
    have he := (actual_sample_label_hits P R xi H T0 T1 qProd qA qE Ds C0 As b a hP hT1 hR hxi hH hC0 hbin
      hq hHT hC p t htP hactive (hqtest t ht) j).mpr hhit
    exact he.symm.trans hj
  apply Prod.ext
  · funext t
    apply Fin.ext
    exact congrArg ZMod.val (hlabel t.val (mem_union_left _ t.property))
  · funext i
    apply Fin.ext
    exact congrArg ZMod.val (hlabel (q i) (mem_union_right _ (mem_image_of_mem q (mem_univ i))))

end
end DotJac20261227.Eq1946SmallLiteralSource

