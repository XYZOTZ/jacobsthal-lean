import DotJac20261227.Eq1946ActualSchemeReport
import Mathlib.Data.Nat.ChineseRemainder

namespace DotJac20261227.DayActualSlopeRarity1955
open Finset Filter
open scoped BigOperators Classical Topology
open DotJac20261227.Eq1946SmallLiteralSource DotJac20261227.Eq1946SmallUnits
open DotJac20261227.Eq1946SmallClassApproxDraft DotJac20261227.Eq1946ActualRelative
open DotJac20261227.Eq1939SourceVariance
open JacobsthalQueue.ColumnExpectation
noncomputable section
set_option maxHeartbeats 4000000

theorem literalLabel_injective {p q k l t : ℕ} (b : ℤ) (a : ℕ → ℤ)
    (hq : q.Coprime t) (he : literalLabel p q k b a t = literalLabel p q l b a t) :
    (k : ZMod t) = (l : ZMod t) := by
  unfold literalLabel at he
  have he' := congrArg (fun z : ZMod t => (natUnit (p*q) t : ZMod t) * z) he
  simp only [← mul_assoc, Units.mul_inv, one_mul] at he'
  push_cast at he'
  have hh : (q : ZMod t) * (k : ZMod t) = (q : ZMod t) * (l : ZMod t) := by
    linear_combination -he'
  have hh' := congrArg (fun z : ZMod t => (↑((natUnit q t)⁻¹) : ZMod t) * z) hh
  rw [← natUnit_coe q t hq] at hh'
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using hh'

variable {I : Type*} [Fintype I] [LinearOrder I]

theorem pop_modulus (A : Finset ℕ) (q : I → ℕ)
    (hqinj : Function.Injective q) (hdis : Disjoint A (univ.image q)) :
    (pop A q).card = ∏ t ∈ testPrimes A q, t := by
  classical
  unfold pop
  rw [card_product, card_univ, show assignments q = univ by ext; simp [assignments], card_univ]
  simp only [Fintype.card_pi, Fintype.card_fin]
  change (∏ t ∈ A.attach, t.val) * (∏ i, q i) = _
  have ha : (∏ t ∈ A.attach, (t:ℕ)) = ∏ t∈A,t := prod_attach A (fun t => t)
  rw [ha, testPrimes, prod_union hdis, prod_image]
  intro i _ j _ h
  exact hqinj h

omit [LinearOrder I] in
theorem decoder_modEq (A : Finset ℕ) (hA : ∀t∈A,t.Prime)
    (q : I → ℕ) (hqP : ∀i,(q i).Prime)
    (p qProd k l : ℕ) (b : ℤ) (a : ℕ → ℤ)
    (hqc : ∀t∈testPrimes A q,qProd.Coprime t)
    (he : literalDecoder A hA q hqP p qProd k b a =
          literalDecoder A hA q hqP p qProd l b a) :
    k ≡ l [MOD ∏ t ∈ testPrimes A q, t] := by
  classical
  have htEq : ∀t∈testPrimes A q, k ≡ l [MOD t] := by
    intro t ht
    have htP := test_prime A q hA hqP t ht
    let _ : NeZero t := ⟨htP.ne_zero⟩
    have hval : (literalLabel p qProd k b a t).val =
        (literalLabel p qProd l b a t).val := by
      rcases mem_union.mp ht with htA | htI
      · exact congrArg (fun ω : Ω A q => (ω.1 ⟨t,htA⟩).val) he
      · obtain ⟨i,_,rfl⟩ := mem_image.mp htI
        exact congrArg (fun ω : Ω A q => (ω.2 i).val) he
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp
      (literalLabel_injective b a (hqc t ht) (ZMod.val_injective t hval))
  have ordered : ∀ {r s : ℕ}, r ≤ s →
      (∀t∈testPrimes A q,r ≡ s [MOD t]) →
      r ≡ s [MOD ∏ t ∈ testPrimes A q, t] := by
    intro r s hrs h
    apply (Nat.modEq_iff_dvd' hrs).mpr
    apply Finset.prod_primes_dvd
    · exact fun t ht => (test_prime A q hA hqP t ht).prime
    · exact fun t ht => (Nat.modEq_iff_dvd' hrs).mp (h t ht)
  rcases le_total k l with h|h
  · exact ordered h htEq
  · exact (ordered h (fun t ht => (htEq t ht).symm)).symm

def badSlopes (A : Finset ℕ) (hA : ∀t∈A,t.Prime)
    (q : I → ℕ) (hqP : ∀i,(q i).Prime) (p qProd : ℕ) (b : ℤ) (a : ℕ → ℤ)
    (B : Finset (Ω A q)) : Finset ℕ :=
  (range p).filter (fun k => literalDecoder A hA q hqP p qProd k b a ∈ B)

theorem actual_slope_count (A : Finset ℕ) (hA : ∀t∈A,t.Prime)
    (q : I → ℕ) (hqP : ∀i,(q i).Prime) (hqinj : Function.Injective q) (hdis : Disjoint A (univ.image q))
    (p qProd : ℕ) (b : ℤ) (a : ℕ → ℤ)
    (hqc : ∀t∈testPrimes A q,qProd.Coprime t)
    (B : Finset (Ω A q)) (ε : ℝ) (hε : 0≤ε)
    (hB : (B.card:ℝ)≤((pop A q).card:ℝ)*ε) :
    ((badSlopes A hA q hqP p qProd b a B).card:ℝ) ≤ (p:ℝ)*ε + ((pop A q).card:ℝ) := by
  classical
  let M := (pop A q).card
  have hM : 0<M := population_pos A hA q (fun i => (hqP i).pos)
  let S := badSlopes A hA q hqP p qProd b a B
  let d := literalDecoder A hA q hqP p qProd
  have hc : S.card ≤ ((range (p/M+1)) ×ˢ B).card := by
    apply card_le_card_of_injOn (fun k : ℕ => (k/M,d k b a))
    · intro k hk
      obtain ⟨hkP,hkB⟩ := mem_filter.mp hk
      apply mem_product.mpr
      refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt (mem_range.mp hkP)))),hkB⟩
    · intro k hk l hl he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      have hm := decoder_modEq A hA q hqP p qProd k l b a hqc h2
      rw [←pop_modulus A q hqinj hdis] at hm
      change k % M = l % M at hm
      change k/M = l/M at h1
      calc
        k = k%M + M*(k/M) := (Nat.mod_add_div k M).symm
        _ = l%M + M*(l/M) := by rw [hm,h1]
        _ = l := Nat.mod_add_div l M
  have hB' : (B.card:ℝ)≤(M:ℝ) := by
    exact_mod_cast (show B.card≤M by
      apply card_le_card
      intro x hx
      simp [pop,assignments])
  have hc' : (S.card:ℝ) ≤ ((p/M:ℕ):ℝ)*(B.card:ℝ)+(B.card:ℝ) := by
    rw [card_product,card_range,Nat.add_mul,one_mul] at hc
    exact_mod_cast hc
  have hmul : ((p/M:ℕ):ℝ)*(M:ℝ)≤(p:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self p M
  calc
    _ ≤ ((p/M:ℕ):ℝ)*(B.card:ℝ)+(B.card:ℝ) := hc'
    _ ≤ ((p/M:ℕ):ℝ)*((M:ℝ)*ε)+(M:ℝ) := add_le_add (mul_le_mul_of_nonneg_left hB (by positivity)) hB'
    _ ≤ (p:ℝ)*ε+(M:ℝ) := by rw [←mul_assoc]; exact add_le_add (mul_le_mul_of_nonneg_right hmul hε) le_rfl

open DotJac20261227.Eq1946ActualSchemeFinite DotJac20261227.Eq1946ActualSchemeTests
open DotJac20261227.Eq1946ActualSchemeBudget DotJac20261227.Eq1946ActualSchemeMass
open DotJac20261227.Eq1946ActualSchemeRarity
open DotJac20261227.Eq1946SmallPrimeBad DotJac20261227.Eq1946SmallSourceMeasureGlueDraft
open DotJac20261227.Eq232IndependentDensity
open DotJac20261227.DayCanonicalActualRetention230 (cutoffBeta)
open DotJac20261227.Eq1946SmallMovingScales
open OAI.Erdos970.ErdosInversePrimeBin OAI.Erdos970.ErdosVarianceSmallModel

theorem fixed_scheme_independent {δ lam : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hlam : lam≤3/2) :
  ∀ᶠ w : ℝ in atTop, ∀ (R : ℝ) (J : ℕ) (e₀ : Bool), 0<J →
    (4:ℝ)/5*w^δ≤R →
    R-lam*Real.log w-1≤Real.log J/Real.log w →
    (if e₀ then 2*cutoffBeta w δ≤R else cutoffBeta w δ≤R) →
    ∀ (L : Fin (height w) → Finset ℕ) (_hL : ∀i,L i⊆testP w δ),
    (∀ (i : Fin (height w)) (z : ℤ), ∑t∈(L i).filter (fun t=>⌊Real.log (x w t)⌋=z),Δ w t/(t:ℝ)≤3) →
    ∀ (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
      ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ)),
      ((schemeBad w δ R lam J e₀ L hf).card:ℝ) ≤ ((pop (smallPrimes w) (value L)).card:ℝ)*(2/w^500) := by
  have hi := independent_bad_all.{0,0,0,0} ((1-δ)/2) (by linarith)
  filter_upwards [Real.tendsto_log_atTop.eventually hi,empty_column_budget hδ hlam,actual_W_geometry hδ hδ' hlam,
    actual_H_geometry hδ hδ' hlam,DayRates230.actual_sampling_rates hδ hδ',true_test_budgets δ,
    Real.tendsto_log_atTop.eventually_ge_atTop (6:ℝ),eventually_gt_atTop (1:ℝ)] with w hi hempty hW hH hrates hbudget hv hw
  intro R J e₀ hJ hRlo hJlog hB L hL hQ hf
  let v:=Real.log w
  let A:=smallPrimes w
  let q:=value L
  let d:=Δ w ∘ q
  have hw0:=zero_lt_one.trans hw
  have hv0:=Real.log_pos hw
  obtain ⟨hA,hM,hJM⟩:=actual_small_mass w hw hv J hJ
  have hAp : ∀t∈A,t.Prime ∧ (t:ℝ)≤Real.exp v := by simpa only [v,Real.exp_log hw0] using hA
  have hG : (G v:ℝ)≤v+4 := by unfold G;push_cast;linarith [Nat.ceil_lt_add_one hv0.le]
  have hqP : ∀i,(q i).Prime := support_prime L w δ hL
  have hqinj := value_injective L
  have hcross := small_large_disjoint L w δ hL
  have hcop₁ : ∀i j : Coord L,i≠j → (q i).Coprime (q j) := by
    intro i j hij
    exact (Nat.coprime_primes (hqP i) (hqP j)).mpr (fun eq => hij (hqinj eq))
  have hcop₂ : ∀t∈A,∀i,(t).Coprime (q i) := by
    intro t ht i
    apply (Nat.coprime_primes (hA t ht).1 (hqP i)).mpr
    intro h
    exact Finset.disjoint_left.mp hcross ht (by rw [h];exact mem_image_of_mem _ (mem_univ i))
  have hr (p : Coord L) := hrates (q p) (support_test L w δ hL p)
  have hd : ∀p,1≤d p := fun p=>(hr p).2.2.2.2.2.1.le
  have hratio : ∀p,d p/(q p:ℝ)≤Real.exp (-((1-δ)/2)*v) := fun p=>(hr p).2.2.2.2.2.2.2.1
  have hfull : (J:ℝ)≤ mass J A*Real.exp v/2 := by simpa only [v,Real.exp_log hw0] using hJM
  have hheight : (height w:ℝ)≤8*v+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hWqual : ∀i∈WTags w,qualified (Wplan w δ R lam e₀ L hf i) v q d ∧ Wgeometry (Wplan w δ R lam e₀ L hf i) v J q d := by
    intro i _
    exact hW R J e₀ hJ hJlog hB (hempty R J hJ hRlo hJlog) L hL hQ hf i.1.val (by change i.1.val≤height w; have := i.1.isLt;omega) i.2
  have hHqual : ∀i∈Htags w δ,qualified (Hplan w δ R lam e₀ L hf i).D v q d ∧ Hgeometry (Hplan w δ R lam e₀ L hf i) v ((1-δ)/2) J q d := by
    intro i hi
    obtain ⟨ht,_,hx⟩ := (mem_Htags w δ i).mp hi
    exact hH R J e₀ hJ hJlog hB L hL hQ hf i.1.val i.1.isLt.le i.2.1 i.2.2 ht (by linarith only [hx,hheight])
  obtain ⟨hb,hbands,hN,hWdepth,hHdepth⟩:=hbudget
  have hgood := hi (Coord L) (WTag w) (HTag w) (Band w) (G v) J A hG hAp hM hfull
    q (fun i=>(hqP i).pos) hcop₁ hcop₂ d hd hratio (WTags w) (Htags w δ) (bands w)
    (Wplan w δ R lam e₀ L hf) (Hplan w δ R lam e₀ L hf) (band w) Prod.snd
    hWqual hHqual (fun i hi=>actual_band_membership w δ i hi)
    (by simpa only [v,Real.exp_log hw0] using hb) (by simpa only [v,Real.exp_log hw0] using hbands)
    (fun l _=>by simpa only [v,Real.exp_log hw0] using actual_band_card w δ hw l)
    (fun i hi=>by exact actual_order_lower w i (by have ht := (mem_Htags w δ i).mp hi; exact (by norm_num : (0:ℝ)≤9/10).trans (hrates _ ht.1).2.1))
  simpa only [schemeBad,v,Real.exp_log hw0] using hgood


theorem modulus_small :
    ∀ᶠ w : ℝ in atTop, ∀ (M p : ℕ), 0<M → 0<p →
      Real.log (M:ℝ) ≤ 55*w/(Real.log w)^10 →
      w/(10^5*(Real.log w)^2) ≤ Real.log (p:ℝ) →
      (M:ℝ) ≤ (p:ℝ)/w^420 := by
  have hh : ∀ᶠ v : ℝ in atTop, (10^8:ℝ)*v^3 ≤ Real.exp v := by
    have h := (Real.isLittleO_pow_exp_atTop (n:=3)).bound (by norm_num : (0:ℝ)<1/10^8)
    filter_upwards [h,eventually_ge_atTop (0:ℝ)] with v h hv
    simp only [Real.norm_eq_abs,abs_of_nonneg (show 0≤v^3 by positivity),abs_of_pos (Real.exp_pos _)] at h
    linarith
  filter_upwards [Real.tendsto_log_atTop.eventually hh, Real.tendsto_log_atTop.eventually_ge_atTop (100:ℝ),
    eventually_gt_atTop (2:ℝ)] with w hh hv hw
  intro M p hM hp hm hP
  let v:=Real.log w
  have hvp : 0<v := by linarith
  have hwp : 0<w := by linarith
  have he : (10^8:ℝ)*v^3 ≤ w := by simpa only [v,Real.exp_log hwp] using hh
  have hv8 : (11*10^6:ℝ) ≤ v^8 := by
    calc
      _ ≤ (100:ℝ)^8 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hv _
  have h1 : 55*w/v^10 ≤ w/(2*10^5*v^2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hmul := mul_le_mul_of_nonneg_right hv8 (show 0≤w*v^2 by positivity)
    rw [show v^10=v^8*v^2 by ring]
    nlinarith only [hmul]
  have h2 : 420*v ≤ w/(2*10^5*v^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [he,show 0≤v^3 by positivity]
  have hlog : Real.log (M:ℝ) ≤ Real.log ((p:ℝ)/w^420) := by
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow]
    norm_num
    change Real.log (M:ℝ)≤Real.log (p:ℝ)-420*v
    change Real.log (M:ℝ)≤55*w/v^10 at hm
    change w/(10^5*v^2)≤Real.log (p:ℝ) at hP
    have heq : w/(10^5*v^2) = 2*(w/(2*10^5*v^2)) := by ring
    linarith
  exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog

theorem slope_budget_410 {w p M K : ℝ} (hw : 2≤w) (hp : 0≤p)
    (hM : M≤p/w^420) (hK : K≤p*(2/w^500)+M) :
    K≤p/w^410 := by
  have hwp : 0<w := by linarith
  have hpow (n : ℕ) (hn : 1≤n) : 2≤w^n := by
    exact hw.trans (le_self_pow₀ (show 1≤w by linarith) (by omega))
  have h₁ : 2/w^500≤1/w^420 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [show w^500=w^420*w^80 by ring]
    simpa only [mul_comm (w^420) (2:ℝ),one_mul] using mul_le_mul_of_nonneg_left (hpow 80 (by norm_num)) (show 0≤w^420 by positivity)
  have h₂ : 2/w^420≤1/w^410 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [show w^420=w^410*w^10 by ring]
    simpa only [mul_comm (w^410) (2:ℝ),one_mul] using mul_le_mul_of_nonneg_left (hpow 10 (by norm_num)) (show 0≤w^410 by positivity)
  calc
    K ≤ p*(2/w^500)+M := hK
    _ ≤ p*(1/w^420)+p/w^420 := add_le_add (mul_le_mul_of_nonneg_left h₁ hp) hM
    _ = p*(2/w^420) := by ring
    _ ≤ p*(1/w^410) := mul_le_mul_of_nonneg_left h₂ hp
    _ = _ := by ring


open DotJac20261227.Eq1946ActualSchemeReport

def actualReportSlopes (w δ R lam : ℝ) (J : ℕ) (e₀ : Bool) (L : Fin (height w) → Finset ℕ)
    (hL : ∀i,L i⊆testP w δ)
    (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
      ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ))
    (p qProd : ℕ) (b : ℤ) (a : ℕ→ℤ) : Finset ℕ :=
  (range p).filter (fun k =>
    allTestFails w δ R lam J e₀ L hf
      (literalDecoder (smallPrimes w) (fun t ht=>(small_primes_actual w t ht).1)
        (value L) (support_prime L w δ hL) p qProd k b a))

theorem actual_report_1955 {δ lam : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hlam : lam≤3/2) :
  ∀ᶠ w : ℝ in atTop, ∀ (R : ℝ) (J : ℕ) (e₀ : Bool), 0<J →
    (4:ℝ)/5*w^δ≤R →
    R-lam*Real.log w-1≤Real.log J/Real.log w →
    (if e₀ then 2*cutoffBeta w δ≤R else cutoffBeta w δ≤R) →
    ∀ (L : Fin (height w) → Finset ℕ) (hL : ∀i,L i⊆testP w δ),
    (∀ (i : Fin (height w)) (z : ℤ), ∑t∈(L i).filter (fun t=>⌊Real.log (x w t)⌋=z),Δ w t/(t:ℝ)≤3) →
    ∀ (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
      ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ)),
    ∀ (p qProd : ℕ) (b : ℤ) (a : ℕ→ℤ), 0<p →
      w/(10^5*(Real.log w)^2)≤Real.log (p:ℝ) →
      (∀t∈testPrimes (smallPrimes w) (value L),qProd.Coprime t) →
      ((actualReportSlopes w δ R lam J e₀ L hL hf p qProd b a).card:ℝ)≤(p:ℝ)/w^410 := by
  filter_upwards [fixed_scheme_independent hδ hδ' hlam,true_scheme_modulus hδ hδ',
    all_test_report_iff_bad hδ hδ' hlam,modulus_small,eventually_ge_atTop (2:ℝ)] with w hbad hmod hrep hsmall hw
  intro R J e₀ hJ hR hJlog hB L hL hQ hf p qProd b a hp hplog hqc
  let A := smallPrimes w
  let q := value L
  have hA : ∀t∈A,t.Prime := fun t ht=>(small_primes_actual w t ht).1
  have hqP : ∀i,(q i).Prime := support_prime L w δ hL
  have hqinj := value_injective L
  have hdis := small_large_disjoint L w δ hL
  have hM : 0<(pop A q).card := population_pos A hA q (fun i=>(hqP i).pos)
  have hprod : selectedT0 A q 0*selectedT1 A q 0 = ∏ t∈testPrimes A q,t := by
    unfold selectedT0 selectedT1 part0 part1
    rw [Finset.prod_filter_mul_prod_filter_not]
  have hlog : Real.log ((pop A q).card:ℝ)≤55*w/(Real.log w)^10 := by
    rw [pop_modulus A q hqinj hdis,←hprod]
    exact hmod L hL hQ 0
  have hcard := hbad R J e₀ hJ hR hJlog hB L hL hQ hf
  have hcount := actual_slope_count A hA q hqP hqinj hdis p qProd b a hqc
    (schemeBad w δ R lam J e₀ L hf) (2/w^500) (by positivity) hcard
  have hsame : actualReportSlopes w δ R lam J e₀ L hL hf p qProd b a =
      badSlopes A hA q hqP p qProd b a (schemeBad w δ R lam J e₀ L hf) := by
    ext k
    unfold actualReportSlopes badSlopes
    rw [mem_filter,mem_filter]
    exact and_congr_right (fun _ => hrep R J e₀ hJ hJlog hB L ⟨hL,hQ⟩ hf _)
  rw [hsame]
  exact slope_budget_410 hw (by positivity) (hsmall (pop A q).card p hM hp hlog hplog) hcount


end
end DotJac20261227.DayActualSlopeRarity1955

