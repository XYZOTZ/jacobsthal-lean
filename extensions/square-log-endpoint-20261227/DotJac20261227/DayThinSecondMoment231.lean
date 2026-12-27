import DotJac20261227.DayThinMomentRows231

open Finset Real Filter
open scoped BigOperators Topology
namespace DotJac20261227.DayThinSecondMoment231
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open BuchstabBridge LinearSieveFunctions NormalizedDeficits
open DotJac20261227.DayThinActualFamily231 DotJac20261227.DayThinLayer231
open DotJac20261227.DayThinObservables231 DotJac20261227.DayThinNextExpectation231
open DotJac20261227.DayThinMomentRows231 DotJac20261227.DayThinSchemeWeight231
open DotJac20261227.DayThinTestingDepth230 DotJac20261227.DayThinTestingState231
open DotJac20261227.DayTestingRecurrenceCore231 DotJac20261227.DayThinRates230
open DotJac20261227.DayBernoulli231 DotJac20261227.DayMoment231
open DotJac20261227.Eq1916WordRows DotJac20261227.Eq1907LongWeights
open DotJac20261227.DayOuterModel170 DotJac20261227.DayOuter1893
open DotJac20261227.Eq1946ActualSchemeFinite (height)
noncomputable section
open Classical

lemma signed_mul (e:Bool) (a b:ℝ):a*signed e b=signed e (a*b):=by
  cases e <;> simp [signed]
lemma signed_sum {X:Type*} (e:Bool) (S:Finset X) (f:X→ℝ):
    (∑i∈S,signed e (f i))=signed e (∑i∈S,f i):=by
  cases e <;> simp [signed,sum_neg_distrib]

lemma zList_count_ref (J:ℕ) (w δ R M:ℝ) (e₀:Bool) (a:ℕ→ℤ) (I:List ℕ):
    zList J w δ R M e₀ a I=signed (bitAt e₀ I.length) (sCount J w δ a I-refList w δ R M e₀ I):=by
  unfold zList discrepancy sCount refList
  rw [node_shift]

/-- The actual next-layer contribution is the signed difference of the
true sampled count and reference row sums, on the same sample. -/
theorem next_signed_rows {w δ R lam M:ℝ} (J:ℕ) (e₀:Bool) (a:ℕ→ℤ) (L:LayerSample w) {n:ℕ}
    (hn:n < height w) (S:Finset ℕ):
    Zlayer J w δ R lam M e₀ a (replaceLayer L ⟨n,hn⟩ S) (n+1)=signed (bitAt e₀ (n+1))
      (layerSum S (Δ w) (Ycount J w δ R lam e₀ a L n)-layerSum S (Δ w) (Yref w δ R lam M e₀ L n)) := by
  let G:=GAt w δ R lam e₀ L n
  let T:=LAt w δ R lam e₀ L n
  let u (I:List ℕ) (p:ℕ):=sCount J w δ a (I++[p])-refList w δ R M e₀ (I++[p])
  let f (I:List ℕ):=∑p∈(row w δ R lam e₀ I).filter (fun p=>p∈S),ΔWeight w I*Δ w p*u I p
  rw [next_Zlayer J e₀ a L hn S]
  have he: (∑I∈G\T,∑p∈(row w δ R lam e₀ I).filter (fun p=>p∈S),
      ΔWeight w I*Δ w p*zList J w δ R M e₀ a (I++[p]))=
      signed (bitAt e₀ (n+1)) (∑I∈G\T,f I):=by
    rw [←signed_sum]
    apply sum_congr rfl
    intro I hI
    rw [←signed_sum]
    apply sum_congr rfl
    intro p hp
    have hlen:I.length=n:=(mem_GAt.mp (mem_sdiff.mp hI).1).1
    rw [zList_count_ref,show (I++[p]).length=n+1 by simp [hlen],signed_mul]
  rw [he]
  congr 1
  have hzero:∑I∈T,f I=0:=sum_eq_zero (fun I hI=>by simp only [f,row_terminal_empty hI,filter_empty,sum_empty])
  have hsum:=sum_sdiff (f:=f) (LAt_subset_GAt w δ R lam e₀ L n)
  rw [hzero,add_zero] at hsum
  rw [hsum]
  unfold f layerSum Ycount Yref parents
  simp_rw [sum_filter]
  have hswap (I:List ℕ):
      (∑p∈row w δ R lam e₀ I,if p∈S then ΔWeight w I*Δ w p*u I p else 0)=
      ∑p∈S,if p∈row w δ R lam e₀ I then ΔWeight w I*Δ w p*u I p else 0:=by
    rw [←sum_filter,←sum_filter]
    congr 1
    ext p;simp only [mem_filter,and_comm]
  simp_rw [hswap]
  rw [sum_comm,←sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  rw [mul_sum, mul_sum, ←sum_sub_distrib]
  apply sum_congr rfl
  intro I hI
  by_cases h:p∈row w δ R lam e₀ I
  · simp only [ite_eq_left h,u];ring
  · simp [h]

lemma signed_sq (e:Bool) (a b:ℝ):signed e (a-b)^2  ≤  2*(a^2+b^2):=by
  cases e <;> simp only [signed,ite_true,Bool.false_eq_true,ite_false,neg_sq] <;>
    nlinarith only [sq_nonneg (a+b)]

lemma ref_moment_scalar (P:Finset ℕ) (Δ Y:ℕ→ℝ) {M w K:ℝ}
    (hM:0  ≤  M) (hw:1  ≤  w) (hK:0  ≤  K)
    (hΔ:∀p∈P,0 < Δ p) (hY:∀p∈P,0  ≤  Y p)
    (hsum:∑p∈P,Y p  ≤  2*K*M*w^17) (hrow:∀p∈P,Δ p*Y p  ≤  K*M*w^16):
    ∑S∈P.powerset,weight P (fun p=>(Δ p)⁻¹) S*(layerSum S Δ Y)^2  ≤  6*K^2*M^2*w^42 := by
  have h0:0  ≤  ∑p∈P,Y p:=sum_nonneg hY
  have h1 : (∑p∈P,Y p)^2  ≤  4*K^2*M^2*w^34:=by
    have hh:=pow_le_pow_left₀ h0 hsum 2
    convert hh using 1;ring
  have h2 : ∑p∈P,Δ p*(Y p)^2  ≤  2*K^2*M^2*w^33:=by
    calc
      _  ≤  ∑p∈P,(K*M*w^16)*Y p:=sum_le_sum (fun p hp=>by
        have hh:=mul_le_mul_of_nonneg_right (hrow p hp) (hY p hp)
        nlinarith only [hh])
      _=(K*M*w^16)*(∑p∈P,Y p):=by rw [mul_sum]
      _  ≤  (K*M*w^16)*(2*K*M*w^17):=mul_le_mul_of_nonneg_left hsum (by positivity)
      _=_:=by ring
  have h34:w^34  ≤  w^42:=pow_le_pow_right₀ hw (by norm_num)
  have h33:w^33  ≤  w^42:=pow_le_pow_right₀ hw (by norm_num)
  linarith only [second_moment P Δ Y hΔ hY,h1,h2,
    mul_le_mul_of_nonneg_left h34 (show 0  ≤  4*K^2*M^2 by positivity),
    mul_le_mul_of_nonneg_left h33 (show 0  ≤  2*K^2*M^2 by positivity)]

/-- Literal genuine (1937) conditional moment. Every hypothesis is an
original actual passed test or original root geometry. Count and
reference row estimates and their Bernoulli moments are derived above. -/
theorem actual_layer_1937 {δ:ℝ} (hδ:0 < δ) (hδ':δ < 1):
    ∀ᶠ w:ℝ in atTop,∀ (J:ℕ) (R lam M:ℝ) (e₀:Bool) (a:ℕ→ℤ) (L:LayerSample w) (n:ℕ) (hn:n < height w),
      0  ≤  M → (if e₀ then 2*DotJac20261227.DayThinActualRetention230.cutoffBeta w δ  ≤  R else DotJac20261227.DayThinActualRetention230.cutoffBeta w δ  ≤  R)→
      (∀i,L i⊆testP w δ)→
      (∀(i:Fin (height w)) (z:ℤ),∑p∈(L i).filter (fun p=>⌊log (x w p)⌋=z),Δ w p/(p:ℝ)  ≤  3)→
      |Wobs J w a (GAt w δ R lam e₀ L n)-M*sPrime w (GAt w δ R lam e₀ L n)|  ≤  M/w^6 →
      (∀t∈testP w δ,Hobs J w a (parents w δ R lam e₀ L n t) t (a t)  ≤  M*w^25) →
      ∑S∈(testP w δ).powerset,weight (testP w δ) (fun p=>(Δ w p)⁻¹) S*
        (Zlayer J w δ R lam M e₀ a (replaceLayer L ⟨n,hn⟩ S) (n+1))^2  ≤ 
          (12*(1+sieveA^2))*M^2*w^42 := by
  filter_upwards [actual_sPrime_bound hδ hδ',actual_reference_rows hδ hδ',actual_test_mass hδ hδ',
    actual_sampling_rates hδ hδ',eventually_gt_atTop (1:ℝ)] with w hsp href hmass hrate hw
  intro J R lam M e₀ a L n hn hM hroot hL hQ hW hH
  have hK : 0 ≤ sieveA := sieveA_pos.le
  have hw0 : 0 < w := zero_lt_one.trans hw
  let P:=testP w δ
  let G:=GAt w δ R lam e₀ L n
  let Y:=Ycount J w δ R lam e₀ a L n
  let V:=Yref w δ R lam M e₀ L n
  have hΔ:∀p∈P,0 < Δ w p:=fun p hp=>zero_lt_one.trans (hrate p hp).2.2.2.2.2.1
  have hΔ1:∀p∈P,Δ w p/(p:ℝ)  ≤  1:=by
    intro p hp
    exact (hrate p hp).2.2.2.2.2.2.2.1.trans (exp_le_one_iff.mpr (by nlinarith [log_pos hw,hδ'.le]))
  have hd:∀I∈G,0  ≤  ΔWeight w I:=by
    intro I hI
    obtain ⟨_,⟨r,b,C,e,hp⟩,_⟩:=mem_GAt.mp hI
    exact prod_nonneg (fun p hp'=> (hΔ p (walk_mem_test hp p (List.mem_toFinset.mp hp'))).le)
  have hY:∀p∈P,0  ≤  Y p:=by
    intro p _
    exact sum_nonneg (fun I hI=>mul_nonneg (hd I (mem_filter.mp hI).1) (Nat.cast_nonneg _))
  have hWupper:Wobs J w a G  ≤  2*M*w^16:=by
    have hs:=mul_le_mul_of_nonneg_left (hsp R lam e₀ L hL hQ n hn.le) hM
    have hw6:1 ≤ w^6:=one_le_pow₀ hw.le
    have hw16:1 ≤ w^16:=one_le_pow₀ hw.le
    have he:M/w^6  ≤  M*w^16:=(div_le_self hM hw6).trans (by simpa using mul_le_mul_of_nonneg_left hw16 hM)
    linarith only [(abs_le.mp hW).2,hs,he]
  have hYsum:= (count_mass_le_W J w δ R lam e₀ a L n hd).trans hWupper
  have hYrow:∀p∈P,Δ w p*Y p  ≤  M*w^25:=fun p hp=>(count_row_le_H J w δ R lam e₀ a L n p (hΔ p hp).le hd).trans (hH p hp)
  have hV:∀p∈P,0  ≤  V p:=fun p hp=>(href R lam M e₀ L n hM hroot p hp).1
  have hVbound:∀p∈P,V p  ≤  sieveA*M*w^16/(p:ℝ):=by
    intro p hp
    apply (href R lam M e₀ L n hM hroot p hp).2.trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hsp R lam e₀ L hL hQ n hn.le) (by positivity)) (Nat.cast_nonneg _)
  have hHarm:∑p∈P,1/(p:ℝ)  ≤  2*w:=by
    have hv:=log_le_sub_one_of_pos (zero_lt_one.trans hw)
    unfold harmonicTotal at hmass
    linarith only [hmass,hv,hw]
  have hVsum:∑p∈P,V p  ≤  2*sieveA*M*w^17:=by
    calc
      _  ≤  ∑p∈P,sieveA*M*w^16/(p:ℝ):=sum_le_sum hVbound
      _=sieveA*M*w^16*(∑p∈P,1/(p:ℝ)):=by
        rw [mul_sum];apply sum_congr rfl;intro p _;ring
      _  ≤  sieveA*M*w^16*(2*w):=mul_le_mul_of_nonneg_left hHarm (by positivity)
      _=_:=by ring
  have hVrow:∀p∈P,Δ w p*V p  ≤  sieveA*M*w^16:=by
    intro p hp
    calc
      _  ≤  Δ w p*(sieveA*M*w^16/(p:ℝ)):=mul_le_mul_of_nonneg_left (hVbound p hp) (hΔ p hp).le
      _=(sieveA*M*w^16)*(Δ w p/(p:ℝ)):=by ring
      _  ≤  _:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hΔ1 p hp) (show 0  ≤  sieveA*M*w^16 by positivity)
  have hmY:=count_layer_1937 P (Δ w) Y hM hw.le hΔ hY hYsum hYrow
  have hmV:=ref_moment_scalar P (Δ w) V hM hw.le sieveA_pos.le hΔ hV hVsum hVrow
  have hθ:∀p∈P,0  ≤  (Δ w p)⁻¹ ∧ (Δ w p)⁻¹  ≤  1:=by
    intro p hp
    exact ⟨inv_nonneg.mpr (hΔ p hp).le,inv_le_one_of_one_le₀ (hrate p hp).2.2.2.2.2.1.le⟩
  calc
    _  ≤  ∑S∈P.powerset,weight P (fun p=>(Δ w p)⁻¹) S*(2*((layerSum S (Δ w) Y)^2+(layerSum S (Δ w) V)^2)):=by
      apply sum_le_sum
      intro S hS
      rw [next_signed_rows J e₀ a L hn S]
      exact mul_le_mul_of_nonneg_left (signed_sq _ _ _) (weight_nonneg P _ hθ (mem_powerset.mp hS))
    _=2*(∑S∈P.powerset,weight P (fun p=>(Δ w p)⁻¹) S*(layerSum S (Δ w) Y)^2)+
      2*(∑S∈P.powerset,weight P (fun p=>(Δ w p)⁻¹) S*(layerSum S (Δ w) V)^2):=by
      rw [mul_sum,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro S _
      ring
    _  ≤  _:=by linarith only [hmY,hmV]

#print axioms next_signed_rows
#print axioms ref_moment_scalar
#print axioms actual_layer_1937
end
end DotJac20261227.DayThinSecondMoment231
