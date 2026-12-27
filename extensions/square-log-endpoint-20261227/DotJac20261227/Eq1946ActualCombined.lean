import DotJac20261227.Eq1962LiteralLargeEvent
import DotJac20261227.Eq1946SmallActualHarmonic
import DotJac20261227.Eq1946EffectiveSource

/-! Uniform genuine literal prime bad-event bound for both height regimes.
This joins the two arithmetic laws on the very same actual (1959) labels
and exact prime bin; no assumed large-H literal rarity remains. -/
namespace DotJac20261227.Eq1946ActualCombined
open Finset Filter
open OAI.Erdos970.ErdosInversePrimeBin OAI.Erdos970.ErdosVarianceSmallModel
open DotJac20261227.Eq1946SmallPrimeBad DotJac20261227.Eq1946SmallMovingScales
open DotJac20261227.Eq1946SmallPrimeDominationDraft DotJac20261227.Eq1946SmallSourceMeasureGlueDraft
open DotJac20261227.Eq1946SmallClassApproxDraft DotJac20261227.Eq1946SmallLiteralSource
open DotJac20261227.Eq1946SmallUnits DotJac20261227.Eq1946SelectedPrimeSplit
open DotJac20261227.Eq1962ActualDeviation DotJac20261227.Eq1962ActualSplit
open DotJac20261227.Eq1962SparseLaw DotJac20261227.Eq1962SparsePattern
open DotJac20261227.Eq1962LiteralLarge DotJac20261227.Eq1962LiteralLargeEvent
open DotJac20261227.Eq1946ActualRelative DotJac20261227.Eq1946RelativeMoments
open DotJac20261227.Eq1939SourceVariance DotJac20261227.Eq232IndependentDensity
open DotJac20261227.Eq232ActualH DotJac20261227.Eq1944Integrated DotJac20261227.Eq232FiniteTests
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 10000000
universe uI uB uT uK

/-- Both heights for the identical literal prime source; exceptional
p|H are still excluded by goodPrimes and charged separately. -/
theorem actual_both_height_bad_all (L b0 cBudget ε : ℝ) (hL : 0 ≤ L) (hb0 : 0<b0) (hcBudget : 1 ≤ cBudget) (hε : 0<ε) :
    ∃ R0 : ℝ, 2 ≤ R0 ∧ ∀ᶠ v : ℝ in atTop,
    ∀ (I : Type uI) [Fintype I] [LinearOrder I] (B : Type uB) [DecidableEq B]
      (T : Type uT) [DecidableEq T] (Ktype : Type uK) [DecidableEq Ktype],
    ∀ (G J : ℕ) (A : Finset ℕ) (hA : ∀t∈A,t.Prime ∧ (t:ℝ) ≤ Real.exp v),
      (G:ℝ) ≤ v+4 → 0 < mass J A → (J:ℝ) ≤ mass J A*Real.exp v/2 → ∀ (q : I → ℕ) (hqP : ∀i,(q i).Prime),
      Function.Injective q → Disjoint A (univ.image q) → ∀ (Δ : I → ℝ), (∀p,1 ≤ Δ p) → (∀p,Δ p/(q p:ℝ) ≤ Real.exp (-b0*v)) → ∀ (bs : Finset B) (ts : Finset T) (bands : Finset Ktype)
      (Dcol : B → Columns (P:=I) G) (Ytest : T → HTest (P:=I) G) (band : T → Ktype) (index : Ktype → ℕ),
      (∀i∈bs,qualified (Dcol i) v q Δ ∧ Wgeometry (Dcol i) v J q Δ) → (∀j∈ts,qualified (Ytest j).D v q Δ ∧ Hgeometry (Ytest j) v b0 J q Δ) → (∀j∈ts,band j∈bands) → (bs.card:ℝ) ≤ (Real.exp v)^2 → (bands.card:ℝ) ≤ (Real.exp v)^2 → (∀l∈bands,((ts.filter (band ·=l)).card:ℝ) ≤ (Real.exp v)^(2*(index l+1))) → (∀j∈ts,1000*(index (band j)+1) ≤ (Ytest j).order) → ∀ (Ntest : ℕ), (∀i∈bs,2*(Dcol i).depth ≤ Ntest) → (∀j∈ts,(Ytest j).order*(Ytest j).D.depth ≤ Ntest) → (Ntest:ℝ) ≤ cBudget*v^2 → ∀ (R D η : ℝ) (H qProd qA qE Ds : ℕ) (C0 As b : ℤ) (a : ℕ → ℤ)
      (hP : ∀p∈primeBin R η,p.Prime),
      R0 ≤ R → 1 ≤ D → xi v/3 ≤ η → η ≤ 1 → 0<H → Int.gcd C0 (H:ℤ)=1 → qProd=qA*qE → H=Ds*qE → C0*(qA:ℤ)=(Ds:ℤ)*b-As → (∀t∈testPrimes A q,qProd.Coprime t) → (∀t∈testPrimes A q,(t:ℝ) ≤ R) → (H:ℝ) ≤ R*(Eq1946SmallMovingScales.Z v)^10 → Real.exp v/(10^5*v^2) ≤ Real.log R → Real.log ((selectedT0 A q H*selectedT1 A q H:ℕ):ℝ) ≤ L*Real.exp v/v^10 → totalScale R (H:ℝ) (C0:ℝ)/(H:ℝ) ≤ (Eq1946SmallMovingScales.Z v)^12 → D*v^5 ≤ Real.log (totalScale R (H:ℝ) (C0:ℝ)) → (∀ i,Real.log (q i:ℝ) ≤ D*v) → ∀ (N k : ℕ), 0<N → (∀t∈A,t ≤ N) → (N:ℝ) ≤ Real.exp v → v^2 ≤ k → ((2*k+1:ℕ):ℝ) ≤ 4*v^2 → (((univ : Finset (goodPrimes (primeBin R η) H)).filter
        (fun p=>literalDecoder A (fun t ht=>(hA t ht).1) q hqP p.val qProd
          (primeK (primeBin R η) H C0 hP p) b a ∈
          actualBad bs ts Dcol Ytest J A q Δ (Real.exp v))).card:ℝ)/
          ((primeBin R η).card:ℝ) ≤ ε/(Real.exp v)^150 := by
  obtain ⟨Rsm,hRsm,hsm⟩ := actual_small_bad_all L b0 cBudget hL hb0 hcBudget
  obtain ⟨Rlg,hRlg,hlg⟩ := actual_deviation_all.{uI,uB,uT,uK} b0 L ε hb0 hε
  let R0 := max Rsm Rlg
  refine ⟨R0,hRsm.trans (le_max_left _ _),?_⟩
  have hE : ∀ᶠ v : ℝ in atTop, (v:ℝ)^5≤Real.exp v := by
    have hh := (Real.isLittleO_pow_exp_atTop (n:=5)).bound (by norm_num : (0:ℝ)<1)
    filter_upwards [hh,eventually_ge_atTop (0:ℝ)] with v hv hp
    simpa only [Real.norm_eq_abs,abs_of_nonneg (show 0≤v^5 by positivity),abs_of_nonneg (Real.exp_pos _).le,one_mul] using hv
  filter_upwards [hsm,hlg,hE,eventually_ge_atTop (max 1 (128*btConstant/ε))] with v hsm hlg hE hv
  intro I _ _ B _ T _ Ktype _ G J A hA hG hMass hJ q hqP hqinj hcross Δ hΔ hratio
    bs ts bands Dcol Ytest band index hDcol hYtest hmap hbs hbds htcount horder
    Ntest hW hHtest hNtest R D η H qProd qA qE Ds C0 As b a hP hR0 hD hη hη1 hH hC0
    hq hHT hC hqtest hInner hHhi hRlog hModlog hGeometric hTlog hqlog N k hN hAN hNv hklo hkhi
  classical
  have hv1 : 1≤v := (le_max_left _ _).trans hv
  have hv0 : 0<v := by linarith
  have hvC : 128*btConstant/ε≤v := (le_max_right _ _).trans hv
  have hR2 : 2≤R := hRsm.trans ((le_max_left _ _).trans hR0)
  have hR : 1<R := by linarith
  have hRpos : 0<R := by linarith
  by_cases hHsmall : (H:ℝ)≤R^((4:ℝ)/5)
  · have hbad := hsm I B T Ktype G J A hA hG hMass hJ q hqP hqinj hcross Δ hΔ hratio
      bs ts bands Dcol Ytest band index hDcol hYtest hmap hbs hbds htcount horder Ntest hW hHtest hNtest
      R D η H qProd qA qE Ds C0 As b a hP ((le_max_left _ _).trans hR0) hD hη hη1 hH hC0 hq hHT hC
      hqtest hInner hHsmall hRlog hModlog hGeometric hTlog hqlog N k hN hAN hNv hklo hkhi
    have hw : 1≤Real.exp v := Real.one_le_exp hv0.le
    have hvw : v≤Real.exp v := by linarith [Real.add_one_le_exp v]
    have hpow : 128*btConstant/ε≤(Real.exp v)^350 := hvC.trans (hvw.trans (le_self_pow₀ hw (by norm_num)))
    have hmul := (div_le_iff₀ hε).mp hpow
    refine hbad.trans ?_
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_right hmul (show 0≤(Real.exp v)^150 by positivity)
    rw [show (Real.exp v)^500=(Real.exp v)^350*(Real.exp v)^150 by rw [←pow_add]]
    nlinarith only [hh]
  · have hHlo : R^((4:ℝ)/5)≤(H:ℝ) := le_of_lt (not_le.mp hHsmall)
    have hH2 : 2≤H := by
      have hh : 1<(H:ℝ) := (Real.one_lt_rpow hR (by norm_num : (0:ℝ)<4/5)).trans_le hHlo
      exact_mod_cast hh
    let hAp : ∀t∈A,t.Prime := fun t ht=>(hA t ht).1
    have hηpos : 0<η := (moving_width_log v η hv0.le hη).1
    have hxinv : 1/(4*(Real.exp v)^20)≤η := by
      refine le_trans ?_ hη
      unfold xi
      rw [div_div]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      linarith only [show 0<(Real.exp v)^20 by positivity]
    have hZ2 : 2≤Eq1946SmallMovingScales.Z v := by
      unfold Eq1946SmallMovingScales.Z
      have hh : 1≤Real.exp v/v^5 := (le_div_iff₀ (by positivity)).mpr (by simpa only [one_mul] using hE)
      exact (show 2≤Real.exp 1 by linarith [Real.add_one_le_exp (1:ℝ)]).trans (Real.exp_le_exp.mpr hh)
    have hRlog' : Real.exp v/(100000*v^2)≤Real.log R := by norm_num at hRlog ⊢; exact hRlog
    obtain ⟨hT0,hT1,hSq,hDiv,hCoprime⟩ := source_moduli_properties A hAp q hqP hqinj hcross H
    obtain ⟨h0,h1⟩ := source_moduli_eq_selected A q H hqinj hcross
    have hModlog' : Real.log ((sourceT0 A q H*sourceT1 A q H:ℕ):ℝ)≤L*Real.exp v/v^10 := by rwa [h0,h1]
    have hGeom' : max (H:ℝ) (|(C0:ℝ)|/R)/(H:ℝ)≤(Eq1946SmallMovingScales.Z v)^12 := hGeometric
    have hpc (p : goodPrimes (primeBin R η) H) : ∀ t∈testPrimes A q,p.val.Coprime t := by
      intro t ht
      have hp := (mem_filter.mp p.property).1
      have hpR := ((mem_primeBin hRpos.le hηpos.le p.val).mp hp).2.1
      have hpLt : t<p.val := by exact_mod_cast (hInner t ht).trans_lt hpR
      exact (Nat.coprime_primes (hP p.val hp) (test_prime A q hAp hqP t ht)).mpr (fun he=>hpLt.ne he.symm)
    let bd := targetPair A hAp q hqP hqinj hcross H qProd Ds b As a
    let T0 := sourceT0 A q H
    let T1 := sourceT1 A q H
    let qu := natUnit qA T1
    let uH := natUnit H T1
    let E := actualBad bs ts Dcol Ytest J A q Δ (Real.exp v)
    let Q := (univ : Finset (goodPrimes (primeBin R η) H)).filter
      (fun p=>literalDecoder A hAp q hqP p.val qProd (primeK (primeBin R η) H C0 hP p) b a∈E)
    let S := event R η H T0 T1 C0 hP (fromForbidden hT0 hT1 bd.1 bd.2 qu uH
      (sourceForbidden A hAp q (fun i=>(hqP i).pos) (largePairwise q hqP hqinj) (largeCross A hAp q hqP hcross) H E))
    have hlarge := hlg I B T Ktype R η (Eq1946SmallMovingScales.Z v) ((le_max_right _ _).trans hR0) hηpos hη1 hRlog' hxinv hZ2
      (by unfold Eq1946SmallMovingScales.Z; rw [Real.log_exp]) H G J A hH2 hG hA hAp hMass hJ
      q (fun i=>(hqP i).pos) (largePairwise q hqP hqinj) (largeCross A hAp q hqP hcross)
      hT0 hT1 hSq (fun t _ ht=>ht.trans hDiv) hCoprime.symm hHlo hHhi hModlog' C0 hC0 hGeom' hP bd.1 bd.2 qu uH
      Δ hΔ hratio bs ts bands Dcol Ytest band index hDcol hYtest hmap hbs hbds htcount horder
    have hsub : Q⊆S := by
      intro p hp
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      exact literal_pattern_mem A hAp q hqP hqinj hcross R η H qProd qA qE Ds C0 As b a hP hT0 hT1
        hq hHT hC p (hpc p) hqtest E (mem_filter.mp hp).2
    have hcard : (Q.card:ℝ)≤S.card := by exact_mod_cast card_le_card hsub
    have hbound : (Q.card:ℝ)/((primeBin R η).card:ℝ)≤ε/(Real.exp v)^150 :=
      (div_le_div_of_nonneg_right hcard (by positivity)).trans hlarge
    exact hbound

end
end DotJac20261227.Eq1946ActualCombined