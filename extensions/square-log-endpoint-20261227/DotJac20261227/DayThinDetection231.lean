import DotJac20261227.DayThinIntegratedMoment231
import DotJac20261227.DayActualExpectedTerminal231
import DotJac20261227.DayDetectionScalar231
import DotJac20261227.DayThinQualifyMeasure231

open Finset Real Filter
open scoped BigOperators Topology
namespace DotJac20261227.DayThinDetection231
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open BuchstabBridge LinearSieveFunctions NormalizedDeficits
open DotJac20261227.DayThinPassing231 DotJac20261227.DayThinLayer231
open DotJac20261227.DayThinActualFamily231 DotJac20261227.DayThinObservables231
open DotJac20261227.DayThinNextExpectation231 DotJac20261227.DayThinPrefixLaw231
open DotJac20261227.DayThinIntegrated231 DotJac20261227.DayThinIntegratedMoment231
open DotJac20261227.DayThinQualifyMeasure231 DotJac20261227.DayDetectionScalar231
open DotJac20261227.DayThinTestingLeaves230 DotJac20261227.DayThinTestingTotal230
open DotJac20261227.DayEarlyBadPrefix230 (μ)
open DotJac20261227.Eq1946ActualSchemeFinite (height testP Δ)
open DotJac20261227.Eq1946ActualSchemeDetection (qualifies)
open DotJac20261227.DayBernoulli231 DotJac20261227.DayFirstFailure231
noncomputable section
open Classical

def truncMass (w δ R lam:ℝ) (e₀:Bool) (n:ℕ):ℝ:=
    ∑I∈terminalAt w δ R lam e₀ n,pathWeight I

lemma truncMass_nonneg (w δ R lam:ℝ) (e₀:Bool) (n:ℕ):0  ≤  truncMass w δ R lam e₀ n:=sum_nonneg (fun I _=>pathWeight_nonneg I)

lemma trunc_nonneg {w δ:ℝ} (hΔ:∀p∈testP w δ,1  ≤  Δ w p)
    (R lam:ℝ) (e₀:Bool) (n:ℕ) (S:Selection w):0  ≤  DayThinIntegrated231.trunc w δ R lam e₀ n S:=by
  unfold DayThinIntegrated231.trunc sPrime
  apply sum_nonneg
  intro I hI
  obtain ⟨_,⟨r,b,C,e,hp,_⟩,_⟩:=mem_LAt.mp hI
  have hW:∀ p∈I,p∈testP w δ:=walk_mem_test hp
  have hD:0  ≤  ΔWeight w I:=prod_nonneg (fun p hp=>zero_le_one.trans (hΔ p (hW p (List.mem_toFinset.mp hp))))
  exact mul_nonneg hD (pathWeight_nonneg I)

/-- Actual expected truncated leaf weight dominates any passed-prefix
integral of the same weight, by nonnegativity and the exact independent
selection cancellation proved for actual terminal lists. -/
lemma trunc_integral_le {w δ:ℝ} (hw:0 < w) (hΔ:∀p∈testP w δ,1  ≤  Δ w p)
    (J:ℕ) (R lam M:ℝ) (e₀:Bool) (a:ℕ → ℕ) (n:ℕ) (hn:n  ≤  height w):
    integral (probability w δ) (Event J w δ R lam M e₀ a n) (DayThinIntegrated231.trunc w δ R lam e₀ n)  ≤  truncMass w δ R lam e₀ n := by
  unfold integral
  calc
    _  ≤  ∑S∈omega w δ,probability w δ S*DayThinIntegrated231.trunc w δ R lam e₀ n S:=
      sum_le_sum_of_subset_of_nonneg (Event_subset ..) (fun S hS _=>
        mul_nonneg (actual_probability_nonneg hΔ S hS) (trunc_nonneg hΔ R lam e₀ n S))
    _=_:= by
      exact DotJac20261227.DayActualExpectedTerminal231.expected_terminal_sPrime w δ R lam e₀ hn hw

lemma root_value (J:ℕ) (w δ R lam M:ℝ) (e₀:Bool) (a:ℕ → ℕ) (S:Selection w):
    Z J w δ R lam M e₀ a 0 S=zList J w δ R M e₀ (fun p=>(a p:ℤ)) [] := by
  unfold Z Zlayer
  simp only [GAt_root,sum_singleton,ΔWeight,List.toFinset_nil,prod_empty,one_mul]

lemma event_zero_full {w δ:ℝ} (hw:2  ≤  w) (J:ℕ) (R lam M:ℝ) (e₀:Bool) (a:ℕ → ℕ)
    (hbad:mass (probability w δ) (omega w δ\Event J w δ R lam M e₀ a (height w))  ≤  2/w^60):
    Event J w δ R lam M e₀ a 0=omega w δ:=by
  apply Subset.antisymm (Event_subset ..)
  intro S hS
  refine mem_filter.mpr ⟨hS,?_⟩
  by_contra hnot
  have hEmpty:Event J w δ R lam M e₀ a (height w)=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    intro T hT
    have ht:passed J w δ R lam M e₀ a (layerSample w δ T) 0:=(mem_filter.mp (Event_nested J w δ R lam M e₀ a (Nat.zero_le _) hT)).2
    exact hnot ((passed_congr (fun j hj=>by omega)).mp ht)
  rw [hEmpty,sdiff_empty] at hbad
  unfold mass at hbad
  rw [prob_normalized] at hbad
  have hpow: (2:ℝ)^60  ≤  w^60:=pow_le_pow_left₀ (by norm_num) hw _
  have hw0:0 < w:=by linarith
  have hh: w^60 ≤ 2:=by simpa only [one_mul] using (le_div_iff₀ (pow_pos hw0 60)).mp hbad
  norm_num at hpow
  linarith only [hpow,hh]

/-- Lemma231 actual detection on the literal finite source sampling law.
The true signed discrepancy at the empty selected root is the sole
violation hypothesis, exactly the original (1929). All count and
probability estimates have been proved rather than assumed. -/
theorem actual_detection {δ lam:ℝ} (hδ:0 < δ) (hδ':δ < 1)
    (hSlack:μ*lam < δ-δ^2/2):
    ∀ᶠ w:ℝ in atTop,∀ (J:ℕ) (R M:ℝ) (e₀:Bool) (a:ℕ → ℕ),
      (4/5:ℝ)*w^δ  ≤  R  →  R  ≤  2*w^δ*(log w)^2  → 
      (if e₀ then 2*DotJac20261227.DayThinActualRetention230.cutoffBeta w δ  ≤  R else DotJac20261227.DayThinActualRetention230.cutoffBeta w δ  ≤  R) → 
      0 < M  →  (∀p∈testP w δ,a p < p)  → 
      zList J w δ R M e₀ (fun p=>(a p:ℤ)) []/M < -1/((w^δ)^2*(log w)^12)  → 
      2/w^60 < mass (probability w δ) (omega w δ\Event J w δ R lam M e₀ a (height w)) := by
  let C:ℝ:=sieveA+4
  let K:ℝ:=12*(1+sieveA^2)
  have hC:0  ≤  C:=by dsimp [C];linarith [sieveA_pos]
  have hK:0  ≤  K:=by dsimp [K];positivity
  filter_upwards [integrated_step hδ hδ',integrated_moment hδ hδ',
    detection_error_budget hδ hδ' hSlack hC hK,DotJac20261227.DayThinRates230.actual_sampling_rates hδ hδ',
    eventually_ge_atTop (2:ℝ),tendsto_log_atTop.eventually_ge_atTop (1:ℝ)] with w hstep hmoment herr hrate hw hv
  intro J R M e₀ a hRlo hRhi hroot hM ha hneg
  by_contra! hbad
  let h:=height w+1
  let Ω:=omega w δ
  let p:=probability w δ
  let E₀:=Event J w δ R lam M e₀ a
  let Z₀:=Z J w δ R lam M e₀ a
  let tr:=truncMass w δ R lam e₀
  have hw0:0 < w:=by linarith
  have hΔ:∀p∈testP w δ,1  ≤  Δ w p:=fun p hp=>(hrate p hp).2.2.2.2.2.1.le
  have hpl:∀S∈Ω,0  ≤  p S:=actual_probability_nonneg hΔ
  have hbad':mass p (Ω\E₀ h)  ≤  2/w^60:=by
    change mass p (Ω\Event J w δ R lam M e₀ a (height w+1))  ≤  _
    rw [Event_height]
    exact hbad
  have hE:∀n  ≤  h,E₀ n⊆Ω:=fun n _=>Event_subset ..
  have hnested:∀n < h,E₀ (n+1)⊆E₀ n:=fun n _=>Event_nested J w δ R lam M e₀ a (Nat.le_succ n)
  have hMom:∀n < h,integral p (E₀ n) (fun S=>(Z₀ (n+1) S)^2)  ≤  K*M^2*w^42:=by
    intro n hn
    exact hmoment J R lam M e₀ a n (by dsimp [h] at hn;omega) hM.le ha hroot
  have hrec:∀n < h,integral p (E₀ (n+1)) (Z₀ (n+1))+
      integral p (E₀ n\E₀ (n+1)) (Z₀ (n+1))-C*M/w^6-C*M*tr n  ≤  integral p (E₀ n) (Z₀ n):=by
    intro n hn
    have hn':n  ≤  height w:=by dsimp [h] at hn;omega
    have hs:=hstep J R lam M e₀ a n hn' hM.le hroot
    dsimp only at hs
    have htr:=trunc_integral_le hw0 hΔ J R lam M e₀ a n hn'
    have htr0:=truncMass_nonneg w δ R lam e₀ n
    have hC1:sieveA+1  ≤  C:=by dsimp [C];linarith
    have hC3:3  ≤  C:=by dsimp [C];linarith [sieveA_pos]
    have hL1 : 3*M/w^6  ≤  C*M/w^6:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC3 hM.le) (by positivity)
    have hL2 : (sieveA+1)*M*integral p (E₀ n) (DayThinIntegrated231.trunc w δ R lam e₀ n)  ≤  C*M*tr n:=
      (mul_le_mul_of_nonneg_left htr (by have hh:=sieveA_pos;positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 hM.le) htr0)
    have hpart:=integral_partition p (Z₀ (n+1)) (E₀ n) (E₀ (n+1)) (hnested n hn)
    linarith only [hpart,hs,hL1,hL2]
  have hf:integral p (E₀ h) (Z₀ h)=0:=by
    unfold integral Z₀ Z
    dsimp only [h]
    simp only [Zlayer_after_height,mul_zero,sum_const_zero]
  have hh:=stopped_telescope Ω p hpl E₀ Z₀ tr h hM (by linarith) hK hC hE hnested hbad' hrec hMom hf
  have hEzero:E₀ 0=Ω:=event_zero_full hw J R lam M e₀ a hbad
  rw [hEzero] at hh
  have hroot_val:integral p Ω (Z₀ 0)=zList J w δ R M e₀ (fun p=>(a p:ℤ)) []:=by
    unfold integral Z₀
    simp only [root_value,←sum_mul]
    change (∑S∈omega w δ,probability w δ S)*zList J w δ R M e₀ (fun p=>(a p:ℤ)) [] = _
    rw [prob_normalized,one_mul]
  rw [hroot_val] at hh
  have htrsum:∑n∈range h,tr n=terminalMass w δ R lam e₀:=rfl
  rw [htrsum] at hh
  have hbudget:=herr R e₀ hRlo hRhi hroot
  have hscale:0 < (w^δ)^2*(log w)^12:=by positivity
  have hmul:=mul_lt_mul_of_pos_left hbudget hM
  have hneg':zList J w δ R M e₀ (fun p=>(a p:ℤ)) [] < -M/((w^δ)^2*(log w)^12):=by
    have h: zList J w δ R M e₀ (fun p=>(a p:ℤ)) [] < (-1/((w^δ)^2*(log w)^12))*M:=(div_lt_iff₀ hM).mp hneg
    convert h using 1;ring
  have hhh : -(M*(((height w+1:ℕ):ℝ)*(C/w^6+(K+1)/w^9)+C*terminalMass w δ R lam e₀))  ≤ 
      zList J w δ R M e₀ (fun p=>(a p:ℤ)) []:=by
    convert hh using 1
    dsimp [h];ring
  change M * (((height w+1:ℕ):ℝ)*(C/w^6+(K+1)/w^9)+C*terminalMass w δ R lam e₀) < M*(1/((w^δ)^2*(log w)^12)) at hmul
  rw [mul_one_div] at hmul
  have hcontra:= (neg_lt_neg hmul).trans_le hhh
  rw [←neg_div] at hcontra
  exact (not_lt_of_ge hcontra.le) hneg'

/-- Removing the actual qualification failures leaves the original
pointwise qualified detection probability ≥ w^-60. -/
theorem qualified_detection {δ lam:ℝ} (hδ:0 < δ) (hδ':δ < 1)
    (hSlack:μ*lam < δ-δ^2/2):
    ∀ᶠ w:ℝ in atTop,∀ (J:ℕ) (R M:ℝ) (e₀:Bool) (a:ℕ → ℕ),
      (4/5:ℝ)*w^δ  ≤  R  →  R  ≤  2*w^δ*(log w)^2  → 
      (if e₀ then 2*DotJac20261227.DayThinActualRetention230.cutoffBeta w δ  ≤  R else DotJac20261227.DayThinActualRetention230.cutoffBeta w δ  ≤  R) → 
      0 < M  →  (∀p∈testP w δ,a p < p)  → 
      zList J w δ R M e₀ (fun p=>(a p:ℤ)) []/M < -1/((w^δ)^2*(log w)^12)  → 
      1/w^60  ≤  ∑S∈(omega w δ).filter (fun S=>qualifies w δ (layerSample w δ S) ∧
        ¬passed J w δ R lam M e₀ a (layerSample w δ S) (height w)),probability w δ S := by
  filter_upwards [actual_detection hδ hδ' hSlack,actual_bad_qualification hδ hδ',
    DotJac20261227.DayThinRates230.actual_sampling_rates hδ hδ',eventually_gt_atTop (1:ℝ)] with w hdet hqual hrate hw
  intro J R M e₀ a hRlo hRhi hroot hM ha hneg
  let Ω:=omega w δ
  let E:=Event J w δ R lam M e₀ a (height w)
  let Q:=Ω.filter (fun S=>qualifies w δ (layerSample w δ S) ∧ ¬passed J w δ R lam M e₀ a (layerSample w δ S) (height w))
  let N:=Ω.filter (fun S=>¬qualifies w δ (layerSample w δ S))
  have hΔ:∀p∈testP w δ,1  ≤  Δ w p:=fun p hp=>(hrate p hp).2.2.2.2.2.1.le
  have hsub:Ω\E⊆Q∪N:=by
    intro S hS
    have hs: S∈Ω:=(mem_sdiff.mp hS).1
    have hfail:¬passed J w δ R lam M e₀ a (layerSample w δ S) (height w):=fun h=>(mem_sdiff.mp hS).2 (mem_filter.mpr ⟨hs,h⟩)
    by_cases hqual:qualifies w δ (layerSample w δ S)
    · exact mem_union_left N (mem_filter.mpr ⟨hs,hqual,hfail⟩)
    · exact mem_union_right Q (mem_filter.mpr ⟨hs,hqual⟩)
  have hdis:Disjoint Q N:=by
    apply disjoint_left.mpr
    intro S hS hN
    exact (mem_filter.mp hN).2 (mem_filter.mp hS).2.1
  have hsum:(∑S∈Ω\E,probability w δ S)  ≤  (∑S∈Q,probability w δ S)+(∑S∈N,probability w δ S):=by
    rw [←sum_union hdis]
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro S hS _
    exact actual_probability_nonneg hΔ S (by rcases mem_union.mp hS with h|h <;> exact (mem_filter.mp h).1)
  have hb:=hdet J R M e₀ a hRlo hRhi hroot hM ha hneg
  unfold mass at hb
  have he:w^(-61:ℝ)  ≤  1/w^60:=by
    rw [←rpow_natCast,one_div,←rpow_neg (zero_lt_one.trans hw).le]
    apply rpow_le_rpow_of_exponent_le hw.le
    norm_num
  change 2/w^60 < ∑S∈Ω\E,probability w δ S at hb
  change (∑S∈N,probability w δ S) ≤ w^(-61:ℝ) at hqual
  change 1/w^60 ≤ ∑S∈Q,probability w δ S
  by_contra! hQbad
  have hcontra:2/w^60 < 1/w^60+1/w^60:=(hb.trans_le hsum).trans (add_lt_add_of_lt_of_le hQbad (hqual.trans he))
  rw [show (1:ℝ)/w^60+1/w^60=2/w^60 by ring] at hcontra
  exact (lt_irrefl _) hcontra

#print axioms trunc_integral_le
#print axioms actual_detection
#print axioms qualified_detection
end
end DotJac20261227.DayThinDetection231
