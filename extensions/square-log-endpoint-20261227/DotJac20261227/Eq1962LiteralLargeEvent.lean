import DotJac20261227.Eq1962LiteralLarge
import DotJac20261227.DayMovingPopulationTransfer

/-! Every actual prime whose literal source residue tuple is bad lies in
the large-height (1961) sparse pattern event used by the verified sieve.
In fact the patterns are reconstructed exactly. -/
namespace DotJac20261227.Eq1962LiteralLargeEvent
open Finset Filter
open OAI.Erdos970.ErdosVarianceSmallModel OAI.Erdos970.ErdosInversePrimeBin
open DotJac20261227.Eq1946SmallUnits DotJac20261227.Eq1946SmallLiteralSource
open DotJac20261227.Eq1946SmallClassApproxDraft DotJac20261227.Eq1946SelectedPrimeSplit
open DotJac20261227.Eq1962ActualSplit DotJac20261227.Eq1962SparsePattern
open DotJac20261227.Eq1962SparseAffine DotJac20261227.Eq1962SparseLaw
open DotJac20261227.Eq1962LiteralLarge DotJac20261227.Eq1946ActualRelative
open DotJac20261227.Eq1939SourceVariance
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 12000000
variable {I : Type*} [Fintype I]

/-- Cancellation by the genuinely available prime unit, valid also on
ZMod composite moduli (not assuming a field). -/
theorem unit_cancel {t : ℕ} (u : (ZMod t)ˣ) (x y : ZMod t)
    (h : (u:ZMod t)*x=(u:ZMod t)*y) : x=y := by
  have hh := congrArg (fun z:ZMod t=>(↑(u⁻¹):ZMod t)*z) h
  simpa only [←mul_assoc,Units.inv_mul,one_mul] using hh

/-- The two CRT position coordinates computed from literal k0,m0 decode
precisely to every literal forbidden position of the sampled prime. -/
theorem actual_position_decode (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : I→ℕ) (hqP : ∀i,(q i).Prime)
    (hqinj : Function.Injective q) (hcross : Disjoint A ((univ : Finset I).image q))
    (H qProd qA qE Ds p k : ℕ) (C0 As b m : ℤ) (a : ℕ→ℤ)
    [NeZero (sourceT0 A q H)] [NeZero (sourceT1 A q H)]
    (hq : qProd=qA*qE) (hH : H=Ds*qE) (hC : C0*(qA:ℤ)=(Ds:ℤ)*b-As)
    (hpm : (p:ℤ)*m=C0+(H:ℤ)*(k:ℤ))
    (hpc : ∀t∈testPrimes A q,p.Coprime t) (hqc : ∀t∈testPrimes A q,qProd.Coprime t) :
    let bd := targetPair A hA q hqP hqinj hcross H qProd Ds b As a
    let T0 := sourceT0 A q H
    let T1 := sourceT1 A q H
    let jp := positionPair bd.1 bd.2 (natUnit p T0) (natUnit p T1) (natUnit qA T1) (natUnit H T1) k m
    sourceJoint A hA q (fun i=>(hqP i).pos) (largePairwise q hqP hqinj) (largeCross A hA q hqP hcross) H jp =
      literalDecoder A hA q hqP p qProd k b a := by
  dsimp only
  let T0 := sourceT0 A q H
  let T1 := sourceT1 A q H
  let bd := targetPair A hA q hqP hqinj hcross H qProd Ds b As a
  let u0 := natUnit p T0
  let u1 := natUnit p T1
  let qu := natUnit qA T1
  let uH := natUnit H T1
  let jp := positionPair bd.1 bd.2 u0 u1 qu uH k m
  have hpcT := source_coprime_moduli A q H p hqinj hcross hpc
  have hqcT := source_coprime_moduli A q H qProd hqinj hcross hqc
  obtain ⟨_,_,_,_,hH0⟩ := source_moduli_properties A hA q hqP hqinj hcross H
  have hqAd : qA∣qProd := by rw [hq]; exact dvd_mul_right qA qE
  have hu0 : (u0:ZMod T0)=(p:ZMod T0) := natUnit_coe p T0 hpcT.1
  have hu1 : (u1:ZMod T1)=(p:ZMod T1) := natUnit_coe p T1 hpcT.2
  have hqu : (qu:ZMod T1)=(qA:ZMod T1) := natUnit_coe qA T1 (hqcT.2.of_dvd_left hqAd)
  have huH : (uH:ZMod T1)=(H:ZMod T1) := natUnit_coe H T1 (hH0.of_dvd_left (dvd_mul_right H T0))
  obtain ⟨he0,he1⟩ := position_equations bd.1 bd.2 u0 u1 qu uH k m
  have he0' : (k:ZMod T0)+(p:ZMod T0)*jp.1=bd.1 := by simpa only [hu0] using he0
  have he1' : (p:ZMod T1)*(qA:ZMod T1)*((m:ZMod T1)+(H:ZMod T1)*jp.2)=bd.2 := by
    simpa only [hu1,hqu,huH] using he1
  have hproj (i : Index A I) :
      (((splitting A hA q hqP hqinj hcross H jp i).val:ℕ):ZMod (rMod A q i)) =
        literalLabel p qProd k b a (rMod A q i) := by
    let t := rMod A q i
    have htmem := index_test_prime A q i
    have ht := test_prime A q hA hqP t htmem
    have hpt := hpc t htmem
    have hqt := hqc t htmem
    have hpqt : (p*qProd).Coprime t := hpt.mul_left hqt
    by_cases hi : t∣H
    · let hd := source_prime_dvd0 A q H t hqinj hcross htmem hi
      let f := ZMod.castHom hd (ZMod t)
      have he := congrArg f he0'
      simp only [map_add,map_mul,map_natCast] at he
      have htar := target_projection0 A hA q hqP hqinj hcross H qProd Ds b As a i hi
      have hpr := split_projection0 A hA q hqP hqinj hcross H i hi jp
      change (k:ZMod t)+(p:ZMod t)*f jp.1=f bd.1 at he
      change f bd.1=canonicalBeta0 qProd b a t at htar
      change (((splitting A hA q hqP hqinj hcross H jp i).val:ℕ):ZMod t)=f jp.1 at hpr
      rw [htar,←hpr] at he
      have hL := literal_affine0 p qProd k t b a ht hpqt
      have hmul : (p:ZMod t)*(((splitting A hA q hqP hqinj hcross H jp i).val:ℕ):ZMod t)=
          (p:ZMod t)*literalLabel p qProd k b a t := by linear_combination he-hL
      rw [←natUnit_coe p t hpt] at hmul
      exact unit_cancel (natUnit p t) _ _ hmul
    · let hd := source_prime_dvd1 A q H t hqinj hcross htmem hi
      let f := ZMod.castHom hd (ZMod t)
      have he := congrArg f he1'
      simp only [map_add,map_mul,map_natCast,map_intCast] at he
      have htar := target_projection1 A hA q hqP hqinj hcross H qProd Ds b As a i hi
      have hpr := split_projection1 A hA q hqP hqinj hcross H i hi jp
      change (p:ZMod t)*(qA:ZMod t)*((m:ZMod t)+(H:ZMod t)*f jp.2)=f bd.2 at he
      change f bd.2=canonicalBeta1 Ds As a t at htar
      change (((splitting A hA q hqP hqinj hcross H jp i).val:ℕ):ZMod t)=f jp.2 at hpr
      rw [htar,←hpr] at he
      have hL := literal_affine1 H qProd qA qE Ds p k t C0 As b m a ht hpqt hq hH hC hpm
      let u := natUnit p t*natUnit qA t*natUnit H t
      have hu : (u:ZMod t)=(p:ZMod t)*(qA:ZMod t)*(H:ZMod t) := by
        simp only [u,Units.val_mul,natUnit_coe p t hpt,natUnit_coe qA t (hqt.of_dvd_left hqAd),
          natUnit_coe H t (ht.coprime_iff_not_dvd.mpr hi).symm]
      have hmul : (u:ZMod t)*(((splitting A hA q hqP hqinj hcross H jp i).val:ℕ):ZMod t) =
          (u:ZMod t)*literalLabel p qProd k b a t := by
        rw [hu]
        linear_combination he-hL
      exact unit_cancel u _ _ hmul
  have hiEq (i : Index A I) : splitting A hA q hqP hqinj hcross H jp i =
      literalFin p qProd k (rMod A q i) b a (rMod_pos A hA q (fun i=>(hqP i).pos) i) := by
    let _ : NeZero (rMod A q i) := ⟨(rMod_pos A hA q (fun i=>(hqP i).pos) i).ne'⟩
    apply Fin.ext
    have hh := congrArg ZMod.val (hproj i)
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (splitting A hA q hqP hqinj hcross H jp i).isLt] at hh
    exact hh
  change sourceJoint A hA q (fun i=>(hqP i).pos) (largePairwise q hqP hqinj) (largeCross A hA q hqP hcross) H jp = _
  apply Prod.ext
  · funext t
    exact hiEq (Sum.inl t)
  · funext t
    exact hiEq (Sum.inr t)

private theorem val_nat_as_int (n T : ℕ) [NeZero T] : ((n:ZMod T).val:ℤ)=(n:ℤ)%(T:ℤ) := by
  simpa only [Int.cast_natCast] using (ZMod.val_intCast (n:=T) (n:ℤ))

/-- This is the exact literal-prime→large-height pattern bridge, with
beta/delta choices fixed independently of sampled p. -/
theorem literal_pattern_mem (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : I→ℕ) (hqP : ∀i,(q i).Prime)
    (hqinj : Function.Injective q) (hcross : Disjoint A ((univ : Finset I).image q))
    (R eta : ℝ) (H qProd qA qE Ds : ℕ) (C0 As b : ℤ) (a : ℕ→ℤ)
    (hP : ∀p∈primeBin R eta,p.Prime) (hT0 : 0<sourceT0 A q H) (hT1 : 0<sourceT1 A q H)
    (hq : qProd=qA*qE) (hH : H=Ds*qE) (hC : C0*(qA:ℤ)=(Ds:ℤ)*b-As)
    (p : goodPrimes (primeBin R eta) H) (hpc : ∀t∈testPrimes A q,p.val.Coprime t)
    (hqc : ∀t∈testPrimes A q,qProd.Coprime t) (E : Finset (Ω A q))
    (he : literalDecoder A hA q hqP p.val qProd (primeK (primeBin R eta) H C0 hP p) b a∈E) :
    let bd := targetPair A hA q hqP hqinj hcross H qProd Ds b As a
    shape R eta H (sourceT0 A q H) (sourceT1 A q H) C0 hP p∈
      fromForbidden hT0 hT1 bd.1 bd.2 (natUnit qA (sourceT1 A q H)) (natUnit H (sourceT1 A q H))
       (sourceForbidden A hA q (fun i=>(hqP i).pos) (largePairwise q hqP hqinj) (largeCross A hA q hqP hcross) H E) := by
  classical
  dsimp only
  let P := primeBin R eta
  let T0 := sourceT0 A q H
  let T1 := sourceT1 A q H
  let _ : NeZero T0 := ⟨hT0.ne'⟩
  let _ : NeZero T1 := ⟨hT1.ne'⟩
  let bd := targetPair A hA q hqP hqinj hcross H qProd Ds b As a
  let k := primeK P H C0 hP p
  let m := primeM P H C0 hP p
  let u0 := natUnit p.val T0
  let u1 := natUnit p.val T1
  let qu := natUnit qA T1
  let uH := natUnit H T1
  let jp := positionPair bd.1 bd.2 u0 u1 qu uH k m
  have hpcT := source_coprime_moduli A q H p.val hqinj hcross hpc
  have hu0 : (u0:ZMod T0)=(p.val:ZMod T0) := natUnit_coe p.val T0 hpcT.1
  have hu1 : (u1:ZMod T1)=(p.val:ZMod T1) := natUnit_coe p.val T1 hpcT.2
  have hpidentity := primeMK_identity P H C0 hP p
  have hdecode := actual_position_decode A hA q hqP hqinj hcross H qProd qA qE Ds p.val k C0 As b m a
    hq hH hC hpidentity hpc hqc
  have hrender : render bd.1 bd.2 qu uH ((u0,u1),jp)=shape R eta H T0 T1 C0 hP p := by
    rw [render_position_pair]
    unfold shape
    rw [show u0.val.val=(p.val:ZMod T0).val from congrArg ZMod.val hu0,
      show u1.val.val=(p.val:ZMod T1).val from congrArg ZMod.val hu1]
    simp only [val_nat_as_int,ZMod.val_intCast,k,m,P,T0,T1]
  rw [←hrender]
  unfold fromForbidden testedPatterns
  apply Finset.mem_map.mpr
  refine ⟨((u0,u1),jp),mem_product.mpr ⟨mem_univ _,?_⟩,rfl⟩
  apply (sourceForbidden_mem A hA q (fun i=>(hqP i).pos) (largePairwise q hqP hqinj)
    (largeCross A hA q hqP hcross) H E jp).mpr
  change sourceJoint A hA q (fun i=>(hqP i).pos) (largePairwise q hqP hqinj) (largeCross A hA q hqP hcross) H jp∈E
  rw [hdecode]
  exact he

end
end DotJac20261227.Eq1962LiteralLargeEvent
