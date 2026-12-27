import DotJac20261227.Eq1946ActualSchemeRarity
import DotJac20261227.Eq1946ActualSchemeBudget
import DotJac20261227.Eq1946ActualSchemeMass
import DotJac20261227.Eq1946SourceLabelMass
import DotJac20261227.Eq1943LargeX

/-! Real fixed qualified scheme of Lemma 232, with literal W/H tests of
its actual retained tree, actual moving test primes, reduced-rational
source cofactor and both height regimes. No abstract test qualification,
modulus budget, rare event, or exceptional divisor bound is supplied. -/
namespace DotJac20261227.Eq1946ActualSchemeOmitted
open Finset Filter
open DotJac20261227.Eq1946ActualSchemeRarity
open OAI.Erdos970.ErdosInversePrimeBin OAI.Erdos970.ErdosVarianceSmallModel
open DotJac20261227.Eq1946ActualSchemeFinite DotJac20261227.Eq1946ActualSchemeTests
open DotJac20261227.Eq1946ActualSchemeBudget DotJac20261227.Eq1946ActualSchemeMass
open DotJac20261227.Eq1946ActualCombined DotJac20261227.Eq1946SourceLabelMass
open DotJac20261227.Eq1946SmallActualHarmonic DotJac20261227.Eq1946EffectiveSource
open DotJac20261227.Eq1946SmallMovingScales DotJac20261227.Eq1946SmallPrimeBad
open DotJac20261227.Eq1946SmallClassApproxDraft DotJac20261227.Eq1946SmallLiteralSource
open DotJac20261227.Eq1946SmallSourceMeasureGlueDraft
open DotJac20261227.Eq232IndependentDensity DotJac20261227.Eq1939SourceVariance
open DotJac20261227.Eq1946ActualRelative DotJac20261227.Eq1946RelativeMoments
open DotJac20261227.DayCanonicalActualRetention230 (ActualWalk parameterA cutoffBeta A_bounds)
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 10000000

/-- Every omitted large-x H test is deterministically good for every
literal residue assignment. This is the actual source (1943), not a
claim about its expected value. -/
theorem omitted_H_good {δ lam : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hlam : lam≤3/2) :
    ∀ᶠ w : ℝ in atTop, ∀ (R : ℝ) (J : ℕ) (e₀ : Bool), 0<J  → 
      R-lam*Real.log w-1≤Real.log J/Real.log w  → 
      (if e₀ then 2*cutoffBeta w δ≤R else cutoffBeta w δ≤R)  → 
      ∀ (L : Fin (height w)  →  Finset ℕ),
      (∀i,L i⊆testP w δ)  → 
      (∀ (i : Fin (height w)) (z : ℤ), ∑t∈(L i).filter (fun t=>⌊Real.log (x w t)⌋=z),Δ w t/(t:ℝ)≤3)  → 
      ∀ (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
        ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ)) (i : HTag w),
      i.2.1∈testP w δ  →  4*(height w:ℝ)+10<x w i.2.1  → 
      ∀ω : Ω (smallPrimes w) (value L), Hobs (Hplan w δ R lam e₀ L hf i) J (smallPrimes w) (value L)
        (Δ w ∘ value L) ω≤ mass J (smallPrimes w)*w^25 := by
  filter_upwards [actual_H_fields hδ hδ' hlam,DayRates230.actual_sampling_rates hδ hδ',
    Real.tendsto_log_atTop.eventually_ge_atTop (6:ℝ),eventually_gt_atTop (1:ℝ)] with w hfields hrate hv hw
  intro R J e₀ hJ hJlog hB L hL hQ hf i ht hx ω
  have hw0:=zero_lt_one.trans hw
  have hv0:=Real.log_pos hw
  have hG : (G (Real.log w):ℝ)≤Real.log w+4 := by unfold G;push_cast;linarith [Nat.ceil_lt_add_one hv0.le]
  obtain ⟨_,hMpos,hM⟩ := actual_small_mass w hw hv J hJ
  have hM' : (J:ℝ)≤ mass J (smallPrimes w)*Real.exp (Real.log w) := by
    rw [Real.exp_log hw0]
    have hh := mul_pos hMpos hw0
    linarith only [hM,hh]
  have hp (p : Coord L) : (value L p).Prime := support_prime L w δ hL p
  have hrate' (p : Coord L) := hrate (value L p) (support_test L w δ hL p)
  have hratLower (p : Coord L) : Real.exp (-Real.log w)≤Δ w (value L p)/(value L p:ℝ) := by
    have hq : (0:ℝ)<(value L p:ℝ) := by exact_mod_cast (hp p).pos
    have hr := (hrate' p).2.2.2.2.1.le
    have he : DayRates230.Δ w (value L p)/(value L p:ℝ)=Real.exp (-(Real.log w*DayRates230.rate w (value L p))) := by
      unfold DayRates230.Δ
      rw [Real.rpow_def_of_pos hw0,Real.exp_neg]
      field_simp [hq.ne']
    change Real.exp (-Real.log w)≤DayRates230.Δ w (value L p)/(value L p:ℝ)
    rw [he]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hr hv0.le])
  let Ht:=Hplan w δ R lam e₀ L hf i
  obtain ⟨hqual,hxp,hord,htp,hcop,hex,htr,hprod⟩ := hfields R J e₀ hJ hJlog hB L hL hQ hf i.1.val i.1.isLt.le i.2.1 i.2.2 ht
  have hdepth : (i.1.val:ℝ)≤height w := by exact_mod_cast i.1.isLt.le
  have hlarge : 4*(Ht.D.depth:ℝ)+10<Ht.x := by change 4*(i.1.val:ℝ)+10<x w i.2.1; linarith only [hx,hdepth]
  have hh:=Eq1943LargeX.all_large_x Ht (Real.log w) ((1-δ)/2) (mass J (smallPrimes w)) J hv (by linarith) hG hM'
    (value L) (fun p=>(hp p).pos) (fun p q he=>(Nat.coprime_primes (hp p) (hp q)).mpr (fun eq=>he (value_injective L eq)))
    (Δ w ∘ value L) (fun p=>zero_le_one.trans (hrate' p).2.2.2.2.2.1.le) hratLower hqual hlarge htp hcop hex htr hprod ω.2
  rw [Real.exp_log hw0] at hh
  exact hh


end
end DotJac20261227.Eq1946ActualSchemeOmitted
