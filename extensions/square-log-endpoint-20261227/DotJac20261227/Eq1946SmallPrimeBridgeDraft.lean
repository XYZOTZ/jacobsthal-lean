import OAI.NumberTheory.Jacobsthal.Primes.PrimeEventCounting
import DotJac20261227.Eq1946SmallClassApproxDraft

/-!
DRAFT ONLY, 2026-12-27; NOT COMPILED, because this stage is paper work.
Reuse exact older pinned source, *not* the old fixed-cutoff ModelPoint.
PrimeEventCounting gives the genuine m0,k0 for an actual p. The residue
fibre bound is from the existing real-interval Brun--Titchmarsh theorem.
The new aggregate moduli are T0,T1 from the selected qualified plan,
and the source mass uses the exact integer interval size Jm.

Imports from the old OAI source need a strict/kernel/axiom audit in the
next authorised Lean run. No assumption of a prime count/B-T inequality
is introduced as a local theorem premise.
-/
namespace DotJac20261227.Eq1946SmallPrimeBridgeDraft
open Finset
open OAI.Erdos970.ErdosHyperbolaError
open OAI.Erdos970.ErdosVarianceSmallModel
open DotJac20261227.Eq1946SmallClassApproxDraft
open DotJac20261227.Eq1946SmallPushMass DotJac20261227.Eq1946SmallPushforward
open scoped BigOperators Classical
noncomputable section

/-! ## Exact integer envelope and finite 1960 -/
def envelopeLeft (R xi : ℝ) (C0 : ℤ) : ℤ :=
  ⌈modelLeft R xi (C0:ℝ)⌉

def envelopeSize (R xi : ℝ) (H : ℕ) (C0 : ℤ) : ℕ :=
  (⌈modelRight R xi (H:ℝ) (C0:ℝ)⌉-envelopeLeft R xi C0).toNat

def mIndex (R xi : ℝ) (C0 m : ℤ) : ℕ :=
  (m-envelopeLeft R xi C0).toNat

theorem envelope_size_bounds (R xi : ℝ) (H : ℕ) (C0 : ℤ)
    (hY : 0≤ modelLength R xi (H:ℝ) (C0:ℝ)) :
    modelLength R xi (H:ℝ) (C0:ℝ)-1≤(envelopeSize R xi H C0:ℝ) ∧
      (envelopeSize R xi H C0:ℝ)≤ modelLength R xi (H:ℝ) (C0:ℝ)+1 := by
  let x := modelLeft R xi (C0:ℝ)
  let y := modelLength R xi (H:ℝ) (C0:ℝ)
  let a : ℤ := ⌈x⌉
  let b : ℤ := ⌈x+y⌉
  have hxy : x≤x+y := by dsimp [y]; linarith
  have hab : a≤b := Int.ceil_mono hxy
  have hc : (((b-a).toNat:ℕ):ℤ)=b-a := Int.toNat_of_nonneg (sub_nonneg.mpr hab)
  have hc' := congrArg (fun z:ℤ=>(z:ℝ)) hc
  push_cast at hc'
  have ha : x≤(a:ℝ) := Int.le_ceil x
  have ha' : (a:ℝ)<x+1 := Int.ceil_lt_add_one x
  have hb : x+y≤(b:ℝ) := Int.le_ceil (x+y)
  have hb' : (b:ℝ)<x+y+1 := Int.ceil_lt_add_one (x+y)
  change y-1≤((b-a).toNat:ℝ) ∧ ((b-a).toNat:ℝ)≤y+1
  constructor <;> linarith

/-- Every actual m in the integer enclosure has an exact index n in the
new integral Jm window; no real interval length is treated as an integer. -/
theorem index_of_modelInteger (R xi : ℝ) (H : ℕ) (C0 m : ℤ)
    (hm : m∈modelIntegers R xi (H:ℝ) (C0:ℝ)) :
    mIndex R xi C0 m<envelopeSize R xi H C0 ∧
      m=envelopeLeft R xi C0+(mIndex R xi C0 m:ℤ) := by
  let a := envelopeLeft R xi C0
  let b : ℤ := ⌈modelRight R xi (H:ℝ) (C0:ℝ)⌉
  have h : a≤ m ∧ m<b := mem_Ico.mp hm
  have hn : (((m-a).toNat:ℕ):ℤ)=m-a := Int.toNat_of_nonneg (sub_nonneg.mpr h.1)
  have hJ : (((b-a).toNat:ℕ):ℤ)=b-a :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (h.1.trans h.2.le))
  change (m-a).toNat<(b-a).toNat ∧ m=a+((m-a).toNat:ℤ)
  omega

theorem integer_area (R xi : ℝ) (H : ℕ) (C0 : ℤ)
    (hR : 0<R) (hxi : 0<xi) (hH : 0<H)
    (hY : 2≤ modelLength R xi (H:ℝ) (C0:ℝ)) :
    0<envelopeSize R xi H C0 ∧
    modelLength R xi (H:ℝ) (C0:ℝ)/2≤(envelopeSize R xi H C0:ℝ) ∧
    primeWidth R xi (H:ℝ) (C0:ℝ)*(envelopeSize R xi H C0:ℝ)≤4*xi*R*H := by
  have hHr : 0<(H:ℝ) := by exact_mod_cast hH
  have hJ := envelope_size_bounds R xi H C0 (by linarith)
  have hpos : 0<(envelopeSize R xi H C0:ℝ) := by linarith
  refine ⟨by exact_mod_cast hpos,by linarith,?_⟩
  have hX := primeWidth_pos R xi (H:ℝ) (C0:ℝ) hR hxi hHr
  have hJup : (envelopeSize R xi H C0:ℝ)≤2*modelLength R xi (H:ℝ) (C0:ℝ) := by linarith
  have hh := mul_le_mul_of_nonneg_left hJup hX.le
  have harea := small_model_area R xi (H:ℝ) (C0:ℝ) hR hxi hHr
  nlinarith

/-! ## Arbitrary actual qualified-plan moduli (not fixed cutoff w) -/
theorem selected_moduli (T : Finset ℕ) (hT : ∀t∈T,t.Prime) (H : ℕ) :
    let T0 := ∏t∈T.filter (fun t=>t∣H),t
    let T1 := ∏t∈T.filter (fun t=>¬t∣H),t
    0<T0 ∧ 0<T1 ∧ T0∣H ∧ (H*T0).Coprime T1 ∧
      (H*T0*T1).totient = H.totient*T0*T1.totient := by
  let T0 := ∏t∈T.filter (fun t=>t∣H),t
  let T1 := ∏t∈T.filter (fun t=>¬t∣H),t
  have hT0 : 0<T0 := prod_pos (fun t ht=>(hT t (mem_filter.mp ht).1).pos)
  have hT1 : 0<T1 := prod_pos (fun t ht=>(hT t (mem_filter.mp ht).1).pos)
  have hd : T0∣H := by
    apply Finset.prod_primes_dvd
    · intro t ht
      exact (hT t (mem_filter.mp ht).1).prime
    · intro t ht
      exact (mem_filter.mp ht).2
  have hc : H.Coprime T1 := by
    apply Nat.coprime_prod_right_iff.mpr
    intro t ht
    exact ((hT t (mem_filter.mp ht).1).coprime_iff_not_dvd.mpr (mem_filter.mp ht).2).symm
  have hc' : T0.Coprime T1 := hc.of_dvd_left hd
  have heff : (H*T0).Coprime T1 := hc.mul_left hc'
  have hφ : (H*T0*T1).totient = H.totient*T0*T1.totient := by
    rw [Nat.totient_mul heff,source_totient_product H T0 hd hT0]
    ring
  exact ⟨hT0,hT1,hd,heff,hφ⟩

theorem prime_coprime_selected (S : Finset ℕ) (hS : ∀t∈S,t.Prime)
    (p : ℕ) (hp : p.Prime) (hlarge : ∀t∈S,t<p) :
    p.Coprime (∏t∈S,t) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro t ht
  apply (Nat.coprime_primes hp (hS t ht)).mpr
  exact fun h=> (hlarge t ht).ne h.symm

/-! ## Generalized exact congruence from (1957)--(1959)
The old patternClass proof used T0,T1 from cutoffPrimes; the only necessary
facts are T0∣H, (H*T0).Coprime T1, the two coprimalities, and the literal
product pm=C0+H*k.  This copy specializes those generic arithmetic lemmas
to the new selected moduli. -/
def selectedCoordinateUnit (H T0 : ℕ) (hd : T0∣H) (m : ℤ) (hm : m.natAbs.Coprime H) :
    (ZMod (H*T0))ˣ :=
  ZMod.unitOfIsCoprime m (by
    have hg : Int.gcd m (H:ℤ)=1 := by
      simpa only [Int.gcd_def,Int.natAbs_natCast] using hm.gcd_eq_one
    simpa only [mul_zero,add_zero] using source_product_coprime H T0 hd m 0 hg)

def selectedLiftedNumeratorUnit (H T0 : ℕ) (hd : T0∣H) (C0 : ℤ)
    (hC0 : Int.gcd C0 (H:ℤ)=1) (k : ZMod T0) :
    (ZMod (H*T0))ˣ :=
  ZMod.unitOfIsCoprime (C0+(H:ℤ)*(k.val:ℤ))
    (source_product_coprime H T0 hd C0 k.val hC0)

def selectedRestrictionUnit (H T0 : ℕ) (hd : T0∣H) (C0 : ℤ)
    (hC0 : Int.gcd C0 (H:ℤ)=1) (m : ℤ) (hm : m.natAbs.Coprime H) (k : ZMod T0) :
    (ZMod (H*T0))ˣ :=
  selectedLiftedNumeratorUnit H T0 hd C0 hC0 k*(selectedCoordinateUnit H T0 hd m hm)⁻¹

def reducedClass (H T0 T1 : ℕ) (hd : T0∣H) (hc : (H*T0).Coprime T1)
    (C0 : ℤ) (hC0 : Int.gcd C0 (H:ℤ)=1) (m : ℤ) (hm : m.natAbs.Coprime H)
    (a : (ZMod T1)ˣ) (k : ZMod T0) : ℕ :=
  (Nat.chineseRemainder hc
    (selectedRestrictionUnit H T0 hd C0 hC0 m hm k).val.val a.val.val).val

theorem reducedClass_components (H T0 T1 : ℕ) (hd : T0∣H) (hc : (H*T0).Coprime T1)
    (C0 : ℤ) (hC0 : Int.gcd C0 (H:ℤ)=1) (m : ℤ) (hm : m.natAbs.Coprime H)
    (a : (ZMod T1)ˣ) (k : ZMod T0) :
    Nat.ModEq (H*T0) (reducedClass H T0 T1 hd hc C0 hC0 m hm a k)
      (selectedRestrictionUnit H T0 hd C0 hC0 m hm k).val.val ∧
    Nat.ModEq T1 (reducedClass H T0 T1 hd hc C0 hC0 m hm a k) a.val.val :=
  (Nat.chineseRemainder hc (selectedRestrictionUnit H T0 hd C0 hC0 m hm k).val.val a.val.val).property

theorem reducedClass_coprime (H T0 T1 : ℕ) [NeZero H] [NeZero T0] [NeZero T1]
    (hd : T0∣H) (hc : (H*T0).Coprime T1)
    (C0 : ℤ) (hC0 : Int.gcd C0 (H:ℤ)=1) (m : ℤ) (hm : m.natAbs.Coprime H)
    (a : (ZMod T1)ˣ) (k : ZMod T0) :
    (reducedClass H T0 T1 hd hc C0 hC0 m hm a k).Coprime (H*T0*T1) := by
  have hh := reducedClass_components H T0 T1 hd hc C0 hC0 m hm a k
  have h0 : (reducedClass H T0 T1 hd hc C0 hC0 m hm a k).Coprime (H*T0) := by
    apply (ZMod.isUnit_iff_coprime _ _).mp
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hh.1,ZMod.natCast_zmod_val]
    exact (selectedRestrictionUnit H T0 hd C0 hC0 m hm k).isUnit
  have h1 : (reducedClass H T0 T1 hd hc C0 hC0 m hm a k).Coprime T1 := by
    apply (ZMod.isUnit_iff_coprime _ _).mp
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hh.2,ZMod.natCast_zmod_val]
    exact a.isUnit
  exact h0.mul_right h1

theorem actual_class (H T0 T1 : ℕ) [NeZero H] [NeZero T0] [NeZero T1]
    (hd : T0∣H) (hc : (H*T0).Coprime T1)
    (C0 : ℤ) (hC0 : Int.gcd C0 (H:ℤ)=1) (m : ℤ) (hm : m.natAbs.Coprime H)
    (a : (ZMod T1)ˣ) (k0 : ZMod T0) (p k : ℕ)
    (hEquation : (p:ℤ)*m=C0+(H:ℤ)*(k:ℤ))
    (hp1 : (p:ZMod T1)=(a:ZMod T1)) (hk0 : (k:ZMod T0)=k0) :
    Int.ModEq ((H*T0*T1:ℕ):ℤ) (p:ℤ)
      (reducedClass H T0 T1 hd hc C0 hC0 m hm a k0:ℤ) := by
  have hkNat : Nat.ModEq T0 k k0.val := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [ZMod.natCast_zmod_val]
    exact hk0
  have hkInt := Int.natCast_modEq_iff.mpr hkNat
  have hlift : Int.ModEq ((H:ℤ)*(T0:ℤ)) ((H:ℤ)*(k:ℤ)) ((H:ℤ)*(k0.val:ℤ)) := hkInt.mul_left'
  have hpm : Int.ModEq ((H*T0:ℕ):ℤ) ((p:ℤ)*m) (C0+(H:ℤ)*(k0.val:ℤ)) := by
    simpa only [Nat.cast_mul,←hEquation] using hlift.add_left C0
  have hpmZ : (p:ZMod (H*T0))*(m:ZMod (H*T0)) =
      (selectedLiftedNumeratorUnit H T0 hd C0 hC0 k0:ZMod (H*T0)) := by
    simpa only [selectedLiftedNumeratorUnit,ZMod.coe_unitOfIsCoprime,Int.cast_mul,Int.cast_natCast] using
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr hpm
  have hminv : (m:ZMod (H*T0))*
      (↑((selectedCoordinateUnit H T0 hd m hm)⁻¹):ZMod (H*T0))=1 := by
    simpa only [selectedCoordinateUnit,ZMod.coe_unitOfIsCoprime] using (selectedCoordinateUnit H T0 hd m hm).mul_inv
  have hmul := congrArg (fun x:ZMod (H*T0)=>x*(↑((selectedCoordinateUnit H T0 hd m hm)⁻¹):ZMod (H*T0))) hpmZ
  have hpUnit : (p:ZMod (H*T0))=(selectedRestrictionUnit H T0 hd C0 hC0 m hm k0:ZMod (H*T0)) := by
    simpa only [mul_assoc,hminv,mul_one,selectedRestrictionUnit,Units.val_mul] using hmul
  have hp0 : Nat.ModEq (H*T0) p (selectedRestrictionUnit H T0 hd C0 hC0 m hm k0).val.val := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [ZMod.natCast_zmod_val]
    exact hpUnit
  have hp1' : Nat.ModEq T1 p a.val.val := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [ZMod.natCast_zmod_val]
    exact hp1
  exact Int.natCast_modEq_iff.mpr (Nat.chineseRemainder_modEq_unique hc hp0 hp1')

/-! ## True sample map for actual primeM and primeK -/
abbrev Sample (T1 : ℕ) := (ZMod T1)ˣ × (ℕ×ℕ)

def actualSample (P : Finset ℕ) (R xi : ℝ) (H T0 T1 : ℕ) [NeZero T0] [NeZero T1] (C0 : ℤ)
    (hP : ∀p∈P,p.Prime) (hT1 : ∀p : goodPrimes P H,p.val.Coprime T1)
    (p : goodPrimes P H) : Sample T1 :=
  (ZMod.unitOfCoprime p.val (hT1 p),
    (mIndex R xi C0 (primeM P H C0 hP p),(primeK P H C0 hP p:ZMod T0).val))

def sourceSamples (R xi : ℝ) (H T0 T1 : ℕ) [NeZero T1] (C0 : ℤ) : Finset (Sample T1) :=
  samples (univ : Finset (ZMod T1)ˣ)
    (mRows (envelopeSize R xi H C0) H (envelopeLeft R xi C0)) (range T0)

theorem actualSample_recover_m (P : Finset ℕ) (R xi : ℝ) (H : ℕ) (C0 : ℤ)
    (hP : ∀p∈P,p.Prime) (hR : 0<R) (hxi : 0≤xi) (hH : 0<H)
    (hbin : ∀p∈P,R<(p:ℝ) ∧ (p:ℝ)≤(1+xi)*R)
    (p : goodPrimes P H) :
    mIndex R xi C0 (primeM P H C0 hP p)<envelopeSize R xi H C0 ∧
      primeM P H C0 hP p=envelopeLeft R xi C0+
        (mIndex R xi C0 (primeM P H C0 hP p):ℤ) := by
  have hp := (mem_filter.mp p.property).1
  apply index_of_modelInteger
  exact moving_integer_mem R xi (H:ℝ) (C0:ℝ) (p.val:ℝ) (primeM P H C0 hP p)
    hR hxi (hbin _ hp).1 (hbin _ hp).2 (primeM_bounds P H C0 hP hH p)

theorem actualSample_mem (P : Finset ℕ) (R xi : ℝ) (H T0 T1 : ℕ)
    [NeZero T0] [NeZero T1] (C0 : ℤ)
    (hP : ∀p∈P,p.Prime) (hT1 : ∀p : goodPrimes P H,p.val.Coprime T1)
    (hR : 0<R) (hxi : 0≤xi) (hH : 0<H) (hC0 : Int.gcd C0 (H:ℤ)=1)
    (hbin : ∀p∈P,R<(p:ℝ) ∧ (p:ℝ)≤(1+xi)*R)
    (p : goodPrimes P H) :
    actualSample P R xi H T0 T1 C0 hP hT1 p∈sourceSamples R xi H T0 T1 C0 := by
  have hm := actualSample_recover_m P R xi H C0 hP hR hxi hH hbin p
  have hc := primeM_coprime P H C0 hP hC0 p
  unfold actualSample sourceSamples samples
  apply mem_product.mpr
  refine ⟨mem_univ _,mem_product.mpr ⟨?_,mem_range.mpr (ZMod.val_lt _)⟩⟩
  apply mem_filter.mpr
  exact ⟨mem_range.mpr hm.1,by rw [←hm.2]; exact hc⟩

def sampleFibre (P : Finset ℕ) (R xi : ℝ) (H T0 T1 : ℕ) [NeZero T0] [NeZero T1] (C0 : ℤ)
    (hP : ∀p∈P,p.Prime) (hT1 : ∀p : goodPrimes P H,p.val.Coprime T1)
    (s : Sample T1) : Finset (goodPrimes P H) := by
  classical
  exact univ.filter (fun p=>actualSample P R xi H T0 T1 C0 hP hT1 p=s)

/-- Actual prime fibre is a subset of one true short interval AP. The
signed m, not a fictitious independent coordinate, is used in the bound. -/
theorem fibre_subset (P : Finset ℕ) (R xi : ℝ) (H T0 T1 : ℕ)
    [NeZero H] [NeZero T0] [NeZero T1] (C0 : ℤ)
    (hP : ∀p∈P,p.Prime) (hT1 : ∀p : goodPrimes P H,p.val.Coprime T1)
    (hR : 0<R) (hxi : 0≤xi) (hH : 0<H) (hC0 : Int.gcd C0 (H:ℤ)=1)
    (hbin : ∀p∈P,R<(p:ℝ) ∧ (p:ℝ)≤(1+xi)*R)
    (hd : T0∣H) (hc : (H*T0).Coprime T1) (s : Sample T1)
    (hm : (envelopeLeft R xi C0+(s.2.1:ℤ)).natAbs.Coprime H) :
    (sampleFibre P R xi H T0 T1 C0 hP hT1 s).image Subtype.val ⊆
      residueFibre P (H:ℝ) (C0:ℝ) (envelopeLeft R xi C0+(s.2.1:ℤ)) (H*T0*T1)
        (reducedClass H T0 T1 hd hc C0 hC0 (envelopeLeft R xi C0+(s.2.1:ℤ))
          hm s.1 (s.2.2:ZMod T0):ℤ) := by
  classical
  intro p hp
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  have he := (mem_filter.mp ha).2
  have hidx := actualSample_recover_m P R xi H C0 hP hR hxi hH hbin a
  have hn : mIndex R xi C0 (primeM P H C0 hP a)=s.2.1 :=
    congrArg (fun z : Sample T1=>z.2.1) he
  have hme : primeM P H C0 hP a=envelopeLeft R xi C0+(s.2.1:ℤ) := by
    rw [←hn]
    exact hidx.2
  have hp1 : (a.val:ZMod T1)=(s.1:ZMod T1) := by
    simpa only [actualSample,ZMod.coe_unitOfCoprime] using
      congrArg (fun z : Sample T1=>(z.1:ZMod T1)) he
  have hkval : (primeK P H C0 hP a:ZMod T0).val=s.2.2 :=
    congrArg (fun z : Sample T1=>z.2.2) he
  have hk0 : (primeK P H C0 hP a:ZMod T0)=(s.2.2:ZMod T0) := by
    rw [←hkval,ZMod.natCast_zmod_val]
  have hEq : (a.val:ℤ)*(envelopeLeft R xi C0+(s.2.1:ℤ)) =
      C0+(H:ℤ)*(primeK P H C0 hP a:ℤ) := by
    rw [←hme]
    exact primeMK_identity P H C0 hP a
  have hbounds := primeM_bounds P H C0 hP hH a
  rw [hme] at hbounds
  apply mem_filter.mpr
  refine ⟨mem_filter.mpr ⟨(mem_filter.mp a.property).1,hbounds⟩,?_⟩
  exact actual_class H T0 T1 hd hc C0 hC0 (envelopeLeft R xi C0+(s.2.1:ℤ))
    hm s.1 (s.2.2:ZMod T0) a.val (primeK P H C0 hP a) hEq hp1 hk0

/-! ## Recover the finite logR upper bound without fixed alpha/xi -/
theorem width_lower_from_log (R xi H C0 Z : ℝ)
    (hR : 1<R) (hxi : 0<xi) (hxi1 : xi≤1) (hH : 0<H) (hZ : 0<Z)
    (hInv : 1/Z≤xi) (hRatio : totalScale R H C0/H≤Z^12)
    (hLog : 260*Real.log Z≤Real.log R) :
    R^((19:ℝ)/20)≤primeWidth R xi H C0 := by
  have hRpos : 0<R := by linarith
  have hZpow : Z^13≤R^((1:ℝ)/20) := by
    apply (Real.log_le_log_iff (pow_pos hZ _) (Real.rpow_pos_of_pos hRpos _)).mp
    rw [Real.log_pow,Real.log_rpow hRpos]
    linarith
  apply le_trans _ (primeWidth_lower_Z R xi H C0 Z hRpos hxi hxi1 hH hZ hInv hRatio)
  apply (le_div_iff₀ (pow_pos hZ _)).mpr
  calc
    _ ≤ R^((19:ℝ)/20)*R^((1:ℝ)/20) :=
      mul_le_mul_of_nonneg_left hZpow (Real.rpow_nonneg hRpos.le _)
    _ = R := by rw [←Real.rpow_add hRpos]; norm_num

/-- The scalar logZ relation from (1947),(1949).
This is only the arithmetic comparison of the moving scales. -/
theorem actual_logZ_bound (w v R Z : ℝ) (hw : 0<w) (hv : 0<v)
    (hZ : Real.log Z=w/v^5)
    (hR : w/(10^5*v^2)≤Real.log R) (hv3 : 26000000≤v^3) :
    260*Real.log Z≤Real.log R := by
  rw [hZ]
  apply le_trans _ hR
  have he : 260*(w/v^5)=(260*w)/(v^2*v^3) := by field_simp
  rw [he]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hh := mul_le_mul_of_nonneg_left hv3 (show 0≤w*v^2 by positivity)
  norm_num at hh ⊢
  nlinarith only [hh]

/-- Literally reuse the existing verified-to-be-audited real-interval
BT theorem. Explicit R^(19/20), R^(17/20) inequalities replace the
old theorem's *fixed* alpha/xi asymptotic hypotheses. -/
theorem finite_residue_log_bound : ∃ C B : ℝ,0<C ∧ 1<B ∧
    ∀ (P : Finset ℕ) (R xi H C0 : ℝ) (m : ℤ) (M : ℕ) (b : ℤ),
      1<R → 0<xi → xi≤1 → 0<H → 0<M →
      R^((19:ℝ)/20)≤primeWidth R xi H C0 →
      (M:ℝ)≤R^((17:ℝ)/20) → B≤R^((1:ℝ)/10) →
      (∀ p∈P,p.Prime ∧ R<(p:ℝ) ∧ (p:ℝ)≤(1+xi)*R) →
      ((residueFibre P H C0 m M b).card:ℝ)≤
         C*primeWidth R xi H C0/((M.totient:ℝ)*Real.log R) := by
  obtain ⟨C,B,hC,hB,hBrun⟩ := residue_fibre_prime_bound
  refine ⟨50*C,B,by positivity,hB,?_⟩
  intro P R xi H C0 m M b hR1 hxi hxi1 hH hM hX19 hM17 hB_R hP
  have hR : 0<R := by linarith
  have hlogR : 0<Real.log R := Real.log_pos hR1
  have hMp : 0<(M:ℝ) := by exact_mod_cast hM
  have hphi : 0<(M.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM
  have hX := primeWidth_pos R xi H C0 hR hxi hH
  have hLength : R^((1:ℝ)/10)≤5*primeWidth R xi H C0/(M:ℝ) := by
    apply (le_div_iff₀ hMp).mpr
    calc
      _ ≤ R^((1:ℝ)/10)*R^((17:ℝ)/20) :=
        mul_le_mul_of_nonneg_left hM17 (Real.rpow_nonneg hR.le _)
      _ = R^((19:ℝ)/20) := by rw [←Real.rpow_add hR]; norm_num
      _ ≤ primeWidth R xi H C0 := hX19
      _ ≤ _ := by linarith
  have hLog : (1/10:ℝ)*Real.log R≤Real.log (5*primeWidth R xi H C0/(M:ℝ)) := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hR (1/10)) hLength
    simpa only [Real.log_rpow hR] using hh
  calc
    _ ≤ C*(5*primeWidth R xi H C0)/
        ((M.totient:ℝ)*Real.log (5*primeWidth R xi H C0/(M:ℝ))) :=
      hBrun P R xi H C0 m M b hR hxi hxi1 hH hM (hB_R.trans hLength) hP
    _ ≤ C*(5*primeWidth R xi H C0)/((M.totient:ℝ)*((1/10:ℝ)*Real.log R)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hLog hphi.le)
    _ = _ := by field_simp; norm_num

/-! ## Exact finite fibre-to-measure domination -/
/-- Given the BT upper on one residue fibre above and 1960 area, obtain
the correct per-atom normalized inequality with *integer* Jm.  This
step is entirely scalar arithmetic. -/
theorem normalized_atom (n Jm : ℕ) (R xi X c C H den : ℝ)
    (hR : 1<R) (hxi : 0<xi) (_hX : 0≤X) (hc : 0<c) (hC : 0≤C)
    (hH : 0<H) (hden : 0<den) (hJm : 0<Jm)
    (np : ℝ) (hnp : 0<np)
    (hBin : c*xi*R/Real.log R≤np)
    (hArea : X*(Jm:ℝ)≤4*xi*R*H)
    (hCount : (n:ℝ)≤C*X/(den*Real.log R)) :
    (n:ℝ)/np≤(4*C/c)*(H/((Jm:ℝ)*den)) := by
  have hlog : 0<Real.log R := Real.log_pos hR
  have hJ : 0<(Jm:ℝ) := by exact_mod_cast hJm
  have hNP := (div_le_iff₀ hlog).mp hBin
  have hn := (le_div_iff₀ (mul_pos hden hlog)).mp hCount
  have h1 := mul_le_mul_of_nonneg_right hn hJ.le
  have h2 := mul_le_mul_of_nonneg_left hArea hC
  have h3 : 0≤(4*C/c)*H := by positivity
  have h4 := mul_le_mul_of_nonneg_left hNP h3
  have hpay : (4*C/c)*H*(c*xi*R)=4*C*(xi*R*H) := by field_simp
  have h5 : ((n:ℝ)*den*(Jm:ℝ))*Real.log R≤
       ((4*C/c)*H*np)*Real.log R := by nlinarith only [h1,h2,h4,hpay]
  have h6 : (n:ℝ)*den*(Jm:ℝ)≤(4*C/c)*H*np :=
    le_of_mul_le_mul_right h5 hlog
  apply (div_le_iff₀ hnp).mpr
  have h7 : ((n:ℝ)*((Jm:ℝ)*den))≤((4*C/c)*H)*np := by nlinarith
  have h8 : (n:ℝ)≤(((4*C/c)*H)*np)/((Jm:ℝ)*den) :=
    (le_div_iff₀ (mul_pos hJ hden)).mpr h7
  convert h8 using 1; ring

/-- Sum actual prime fibres over an arbitrary accepted event using the
same finite source-sample positive measure. No independence of primes. -/
theorem sum_event_domination {U Γ : Type*} [DecidableEq U] [DecidableEq Γ]
    (S : Finset U) (V : Finset Γ) (f : U→Γ) (E : Γ→Prop)
    (np W C : ℝ) (_hnp : 0<np)
    (hf : ∀u∈S,f u∈V)
    (hBound : ∀ a∈V,(((S.filter (fun u=>f u=a)).card:ℝ)/np)≤C*W) :
    (((S.filter (fun u=>E (f u))).card:ℝ)/np) ≤
      C*(∑_a∈V.filter E,W) := by
  classical
  have hmaps : (S.filter (fun u=>E (f u)) : Set U).MapsTo f (V.filter E) := by
    intro p hp
    have h := mem_filter.mp hp
    exact mem_filter.mpr ⟨hf p h.1,h.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps,Nat.cast_sum,Finset.sum_div,mul_sum]
  apply sum_le_sum
  intro a ha
  have hE := (mem_filter.mp ha).2
  have he : (S.filter (fun u=>E (f u))).filter (fun u=>f u=a) =
      S.filter (fun u=>f u=a) := by
    ext u
    simp only [mem_filter]
    constructor
    · exact fun h=>⟨h.1.1,h.2⟩
    · rintro ⟨hu,he⟩
      exact ⟨⟨hu,he.symm ▸ hE⟩,he⟩
  rw [he]
  exact hBound a (mem_filter.mp ha).1

end
end DotJac20261227.Eq1946SmallPrimeBridgeDraft



