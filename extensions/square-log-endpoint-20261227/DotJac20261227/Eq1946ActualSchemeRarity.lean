import DotJac20261227.Eq1946ActualSchemeTests
import DotJac20261227.Eq1946ActualSchemeBudget
import DotJac20261227.Eq1946ActualSchemeMass
import DotJac20261227.Eq1946SourceLabelMass
import DotJac20261227.Eq1943LargeX

/-! Real fixed qualified scheme of Lemma 232, with literal W/H tests of
its actual retained tree, actual moving test primes, reduced-rational
source cofactor and both height regimes. No abstract test qualification,
modulus budget, rare event, or exceptional divisor bound is supplied. -/
namespace DotJac20261227.Eq1946ActualSchemeRarity
open Finset Filter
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

/-- True root scale (1917) supplies the empty-column bound, with no
assumption of positive-length retention. -/
theorem empty_column_budget {δ lam : ℝ} (hδ : 0<δ) (hlam : lam≤3/2) :
    ∀ᶠ w : ℝ in atTop, ∀ (R : ℝ) (J : ℕ), 0<J  → 
      (4:ℝ)/5*w^δ≤R  →  R-lam*Real.log w-1≤Real.log J/Real.log w  → 
      1≤(J:ℝ)*Real.exp (-(Real.log w*parameterA w/2)) := by
  have hg : ∀ᶠ v : ℝ in atTop,4*v≤Real.exp (δ*v) := by
    have he := ((tendsto_const_mul_atTop_of_pos hδ).2 tendsto_id).eventually
      ((Real.isLittleO_pow_exp_atTop (n:=1)).bound (show 0<δ/4 by positivity))
    filter_upwards [he,eventually_ge_atTop (0:ℝ)] with v he hv
    simp only [id_eq] at he
    rw [pow_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show 0≤δ*v by positivity),abs_of_nonneg (Real.exp_pos _).le] at he
    apply (mul_le_mul_iff_of_pos_left hδ).mp
    nlinarith only [he]
  filter_upwards [Real.tendsto_log_atTop.eventually hg,Real.tendsto_log_atTop.eventually_ge_atTop (10:ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (1:ℝ),eventually_gt_atTop (1:ℝ)] with w hg hv hl hw
  intro R J hJ hR hJlog
  have hw0:=zero_lt_one.trans hw
  have hv0 := Real.log_pos hw
  obtain ⟨_,hA,_⟩:=A_bounds hv hl
  have hD : 4*Real.log w≤w^δ := by rw [Real.rpow_def_of_pos hw0,mul_comm (Real.log w) δ]; exact hg 
  have hlamMul := mul_le_mul_of_nonneg_right hlam hv0.le
  have hJp : 0<(J:ℝ) := by exact_mod_cast hJ
  have hb : parameterA w/2≤Real.log J/Real.log w := by linarith only [hD,hR,hlamMul,hJlog,hA,hv]
  have he := Real.exp_le_exp.mpr ((le_div_iff₀ hv0).mp hb)
  rw [Real.exp_log hJp] at he
  have hh := mul_le_mul_of_nonneg_right he (Real.exp_pos (-(Real.log w*parameterA w/2))).le
  rw [←Real.exp_add,show parameterA w/2*Real.log w+ -(Real.log w*parameterA w/2)=0 by ring,Real.exp_zero] at hh
  exact hh

def Wplan (w δ R lam : ℝ) (e₀ : Bool) (L : Fin (height w)  →  Finset ℕ)
    (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
      ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ)) (i : WTag w) :=
  columns L w hf i.1.val (by have := i.1.isLt;omega) (isW w δ R lam e₀ i.2)

def Hplan (w δ R lam : ℝ) (e₀ : Bool) (L : Fin (height w)  →  Finset ℕ)
    (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
      ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ)) (i : HTag w) :=
  actualH L w δ R lam e₀ hf i.1.val i.1.isLt.le i.2.1 i.2.2

def schemeBad (w δ R lam : ℝ) (J : ℕ) (e₀ : Bool) (L : Fin (height w)  →  Finset ℕ)
    (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
      ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ)) : Finset (Ω (smallPrimes w) (value L)) :=
  actualBad (WTags w) (Htags w δ) (Wplan w δ R lam e₀ L hf) (Hplan w δ R lam e₀ L hf)
    J (smallPrimes w) (value L) (Δ w ∘ value L) w

/-- Full actual exceptional set for a fixed effective rational label.
It includes the already charged p|H divisors plus exactly the genuine
literal selected-scheme tests. -/
def actualLabelBad (w δ R lam : ℝ) (J : ℕ) (e₀ : Bool) (L : Fin (height w)  →  Finset ℕ)
    (hL : ∀i,L i⊆testP w δ)
    (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
      ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ))
    (X η : ℝ) (a : ℕ → ℕ) (r : ℚ) (qf : ℕ) (hP : ∀p∈primeBin X η,p.Prime) : Finset ℕ :=
  literalBadSet (smallPrimes w) (fun t ht=>(small_primes_actual w t ht).1) (value L) (support_prime L w δ hL)
    (primeBin X η) (H a r qf) qf (C0 a r qf) (bq a qf:ℤ) (fun t=>(a t:ℤ)) hP
    (fun ω=>ω∈schemeBad w δ R lam J e₀ L hf) ∪ ((primeBin X η).filter (fun p=>¬(H a r qf).Coprime p))

/-- Genuine fixed-scheme rarity for real primes in the original moving
bin. Both cardinality and reciprocal mass, including excluded divisors.
The only source premises are the original root and reduced-rational
geometry (1953)/(1958), qualified actual sampled layers, and T* large. -/
theorem actual_selected_rarity {δ lam : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hlam : lam≤3/2) (ε : ℝ) (hε : 0<ε) :
    ∃ X0 : ℝ, 2≤X0 ∧ ∀ᶠ w : ℝ in atTop,
      ∀ (R : ℝ) (J : ℕ) (e₀ : Bool), 0<J  →  (4:ℝ)/5*w^δ≤R  → 
      R-lam*Real.log w-1≤Real.log J/Real.log w  → 
      (if e₀ then 2*cutoffBeta w δ≤R else cutoffBeta w δ≤R)  → 
      ∀ (L : Fin (height w)  →  Finset ℕ) (hL : ∀i,L i⊆testP w δ),
      (∀ (i : Fin (height w)) (z : ℤ), ∑t∈(L i).filter (fun t=>⌊Real.log (x w t)⌋=z),Δ w t/(t:ℝ)≤3)  → 
      ∀ (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
        ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ)),
      ∀ (X η Qplus : ℝ) (a : ℕ → ℕ) (r : ℚ) (qf : ℕ) (hP : ∀p∈primeBin X η,p.Prime),
        X0≤X  →  xi (Real.log w)/3≤η  →  η≤1  →  Squarefree qf  → 
        (∀p∈qf.primeFactors,w^(w^δ)<(p:ℝ))  →  Qplus≤2*(qf:ℝ)  → 
        ((r.den*qE a r qf:ℕ):ℝ)≤X*(Z (Real.log w))^10  → 
        |(r.num:ℝ)|≤Qplus*X*(Z (Real.log w))^10  → 
        w/(10^5*(Real.log w)^2)≤Real.log X  → 
        w^δ*(Real.log w)^5≤Real.log (totalScale X (H a r qf:ℝ) (C0 a r qf:ℝ))  → 
        let B:=actualLabelBad w δ R lam J e₀ L hL hf X η a r qf hP
        B⊆primeBin X η ∧ (B.card:ℝ)/((primeBin X η).card:ℝ)≤ε/w^150 ∧
        ∑p∈B,1/(p:ℝ)≤2*ε/w^150*(∑p∈primeBin X η,1/(p:ℝ)) := by
  obtain ⟨X1,hX1,hboth⟩:=actual_both_height_bad_all.{0,0,0,0} 55 ((1-δ)/2) 400000 (ε/2) (by norm_num) (by linarith) (by norm_num) (by positivity)
  obtain ⟨X2,hX2,hexc⟩:=excluded_bin_ratio (ε/2) (by positivity)
  let X0:=max X1 X2
  refine ⟨X0,hX1.trans (le_max_left _ _),?_⟩
  have hE : ∀ᶠ v : ℝ in atTop,(v:ℝ)^5≤Real.exp v := by
    have hh := (Real.isLittleO_pow_exp_atTop (n:=5)).bound (by norm_num : (0:ℝ)<1)
    filter_upwards [hh,eventually_ge_atTop (0:ℝ)] with v hv hp
    simpa only [Real.norm_eq_abs,abs_of_nonneg (show 0≤v^5 by positivity),abs_of_nonneg (Real.exp_pos _).le,one_mul] using hv
  filter_upwards [Real.tendsto_log_atTop.eventually hboth,Real.tendsto_log_atTop.eventually hexc,
    Real.tendsto_log_atTop.eventually hE,empty_column_budget hδ hlam,actual_W_geometry hδ hδ' hlam,
    actual_H_geometry hδ hδ' hlam,DayRates230.actual_sampling_rates hδ hδ',true_scheme_modulus hδ hδ',
    true_test_budgets δ,real_outer_cutoff hδ',Real.tendsto_log_atTop.eventually_ge_atTop (6:ℝ),eventually_gt_atTop (1:ℝ)] with w hboth hexc hE hempty hW hH hrates hmod hbudget houter hv hw
  intro R J e₀ hJ hRlo hJlog hB L hL hQ hf X η Qplus a r qf hP hX0 hη hη1 hq hOuter hQplus hDen hNum hXlog hT
  let v:=Real.log w
  let A:=smallPrimes w
  let q:=value L
  let d:=Δ w ∘ q
  have hw0:=zero_lt_one.trans hw
  have hv0:=Real.log_pos hw
  have hXp : 0<X := by linarith [hX1,(le_max_left X1 X2).trans hX0]
  have hX : 1<X := by linarith [hX1,(le_max_left X1 X2).trans hX0]
  have hηp : 0<η := (moving_width_log v η hv0.le hη).1
  have hD : 1≤w^δ := Real.one_le_rpow hw.le hδ.le
  have hZ : 2≤Eq1946SmallMovingScales.Z v := by
    unfold Eq1946SmallMovingScales.Z
    have he : 1≤Real.exp v/v^5 := (le_div_iff₀ (by positivity)).mpr (by simpa only [one_mul] using hE)
    exact (show 2≤Real.exp 1 by linarith [Real.add_one_le_exp (1:ℝ)]).trans (Real.exp_le_exp.mpr he)
  obtain ⟨hA,hM,hJM⟩:=actual_small_mass w hw hv J hJ
  have hAp : ∀t∈A,t.Prime ∧ (t:ℝ)≤Real.exp v := by simpa only [v,Real.exp_log hw0] using hA
  have hG : (G v:ℝ)≤v+4 := by unfold G;push_cast;linarith [Nat.ceil_lt_add_one hv0.le]
  have hqP : ∀i,(q i).Prime := support_prime L w δ hL
  have hqinj := value_injective L
  have hcross := small_large_disjoint L w δ hL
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
  obtain ⟨hprod,hEff,hC0,hHp,hApos,hEpos,hcop,hgcd⟩:=effective_source_parameters a r qf hq
  obtain ⟨hHhi,hGeom⟩:=effective_source_height a r qf hq X (Z v) Qplus hX hZ hQplus hDen hNum
  obtain ⟨hInnerU,hqlog⟩:=scheme_test_cutoff L w δ hw hv hδ hL
  have hqtest := effective_source_test_coprime A (fun t ht=>(hA t ht).1) q hqP qf hq (w^(w^δ)) hOuter hInnerU
  have hInner : ∀t∈testPrimes A q,(t:ℝ)≤X := fun t ht=>(hInnerU t ht).trans (houter X hX hXlog)
  have hmod' : Real.log ((selectedT0 A q (H a r qf)*selectedT1 A q (H a r qf):ℕ):ℝ)≤55*Real.exp v/v^10 := by simpa only [v,Real.exp_log hw0] using hmod L hL hQ (H a r qf)
  have hXlog' : Real.exp v/(10^5*v^2)≤Real.log X := by simpa only [v,Real.exp_log hw0] using hXlog
  obtain ⟨N,k,hNp,hAN,hNv,hklo,hkhi⟩:=source_natural_choices v (by linarith) A (fun t ht=>(hAp t ht).2)
  have hgood := hboth (Coord L) (WTag w) (HTag w) (Band w) (G v) J A hAp hG hM hfull
    q hqP hqinj hcross d hd hratio (WTags w) (Htags w δ) (bands w) (Wplan w δ R lam e₀ L hf) (Hplan w δ R lam e₀ L hf)
    (band w) Prod.snd hWqual hHqual (fun i hi=>actual_band_membership w δ i hi)
    (by simpa only [v,Real.exp_log hw0] using hb) (by simpa only [v,Real.exp_log hw0] using hbands)
    (fun l _=>by simpa only [v,Real.exp_log hw0] using actual_band_card w δ hw l)
    (fun i hi=>by exact actual_order_lower w i (by have ht := (mem_Htags w δ i).mp hi; exact (by norm_num : (0:ℝ)≤9/10).trans (hrates _ ht.1).2.1))
    (Ntest w) hWdepth hHdepth hN X (w^δ) η (H a r qf) qf (qA a r qf) (qE a r qf) r.den
    (C0 a r qf) r.num (bq a qf:ℤ) (fun t=>(a t:ℤ)) hP ((le_max_left _ _).trans hX0) hD hη hη1 hHp hgcd hprod hEff hC0 hqtest hInner
    hHhi hXlog' hmod' hGeom hT hqlog N k hNp hAN hNv hklo hkhi
  let P:=primeBin X η
  let Bgood:=literalBadSet A (fun t ht=>(hA t ht).1) q hqP P (H a r qf) qf (C0 a r qf) (bq a qf:ℤ) (fun t=>(a t:ℤ)) hP
    (fun ω=>ω∈schemeBad w δ R lam J e₀ L hf)
  let Bexc:=P.filter (fun p=>¬(H a r qf).Coprime p)
  have hGoodSet : Bgood⊆P := literal_bad_subset _ _ _ _ _ _ _ _ _ _ _ _
  have hExcSet : Bexc⊆P := filter_subset _ _
  have hGoodRatio : (Bgood.card:ℝ)/(P.card:ℝ)≤(ε/2)/w^150 := by
    unfold Bgood literalBadSet schemeBad
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    simpa only [v,Real.exp_log hw0] using hgood
  obtain ⟨hPpos,hExcRatio⟩:=hexc X η (H a r qf) ((le_max_right _ _).trans hX0) hη hη1 hHp hHhi hXlog'
  have hExcRatio' : (Bexc.card:ℝ)/(P.card:ℝ)≤(ε/2)/w^150 := by simpa only [v,Real.exp_log hw0] using hExcRatio
  change (Bgood∪Bexc)⊆P ∧ _
  refine ⟨union_subset hGoodSet hExcSet,?_,?_⟩
  · calc
      _ ≤ ((Bgood.card:ℝ)+(Bexc.card:ℝ))/(P.card:ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast card_union_le Bgood Bexc) hPpos.le
      _ = (Bgood.card:ℝ)/(P.card:ℝ)+(Bexc.card:ℝ)/(P.card:ℝ) := add_div _ _ _
      _ ≤ (ε/2)/w^150+(ε/2)/w^150 := add_le_add hGoodRatio hExcRatio'
      _ = _ := by ring
  · have hbin : ∀p∈P,X<(p:ℝ)∧(p:ℝ)≤(1+η)*X := fun p hp=>((mem_primeBin hXp.le hηp.le p).mp hp).2
    have hh := full_bin_harmonic P Bgood Bexc hGoodSet hExcSet X η ((ε/2)/w^150) ((ε/2)/w^150) hXp hηp.le (by positivity) (by positivity) hbin hGoodRatio hExcRatio'
    refine hh.trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hs : (ε/2)/w^150+(ε/2)/w^150=ε/w^150 := by ring
    rw [hs,show 2*ε/w^150=2*(ε/w^150) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end
end DotJac20261227.Eq1946ActualSchemeRarity