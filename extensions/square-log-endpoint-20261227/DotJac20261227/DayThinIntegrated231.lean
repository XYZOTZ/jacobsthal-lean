import DotJac20261227.DayThinPassing231
import DotJac20261227.DayThinSecondMoment231

open Finset Real Filter
open scoped BigOperators Topology
namespace DotJac20261227.DayThinIntegrated231
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open BuchstabBridge LinearSieveFunctions NormalizedDeficits
open DotJac20261227.DayThinPassing231 DotJac20261227.DayThinLayer231
open DotJac20261227.DayThinActualFamily231 DotJac20261227.DayThinObservables231
open DotJac20261227.DayThinNextExpectation231 DotJac20261227.DayThinPrefixLaw231
open DotJac20261227.DayThinSecondMoment231 DotJac20261227.DayThinMomentRows231
open DotJac20261227.Eq1946ActualSchemeFinite (height testP Δ)
open DotJac20261227.DayBernoulli231 DotJac20261227.DayFirstFailure231
noncomputable section
open Classical

def Z (J:ℕ) (w δ R lam M:ℝ) (e₀:Bool) (a:ℕ → ℕ) (n:ℕ) (S:Selection w):ℝ:=
    Zlayer J w δ R lam M e₀ (fun p=>(a p:ℤ)) (layerSample w δ S) n

def trunc (w δ R lam:ℝ) (e₀:Bool) (n:ℕ) (S:Selection w):ℝ:=
    sPrime w (LAt w δ R lam e₀ (layerSample w δ S) n)

lemma sPrime_congr {w δ R lam:ℝ} {e₀:Bool} {L L':LayerSample w} {n:ℕ}
    (h:∀i:LayerIx w,i.val < n  →  L i=L' i):
    sPrime w (LAt w δ R lam e₀ L n)=sPrime w (LAt w δ R lam e₀ L' n):=by
  rw [LAt_congr_below h]

lemma actual_probability_nonneg {w δ:ℝ} (hΔ:∀p∈testP w δ,1  ≤  Δ w p):
    ∀S∈omega w δ,0  ≤  probability w δ S:=by
  intro S hS
  apply weight_nonneg _ _ _ (mem_powerset.mp hS)
  intro a ha
  have hp:(a.2)∈testP w δ:=(mem_product.mp ha).2
  exact ⟨inv_nonneg.mpr (zero_le_one.trans (hΔ _ hp)),inv_le_one_of_one_le₀ (hΔ _ hp)⟩

lemma prob_normalized (w δ:ℝ):∑S∈omega w δ,probability w δ S=1:=DayBernoulli231.normalize ..

lemma prob_coord {w δ:ℝ} (hΔ:∀p∈testP w δ,1  ≤  Δ w p):
    ∀a∈population w δ,0  ≤  prob w a ∧ prob w a  ≤  1:=by
  intro a ha
  have hp:(a.2)∈testP w δ:=(mem_product.mp ha).2
  exact ⟨inv_nonneg.mpr (zero_le_one.trans (hΔ _ hp)),inv_le_one_of_one_le₀ (hΔ _ hp)⟩

/-- Decompose the integral of a real earlier-prefix score plus the two
actual loss terms; the fixed loss is charged once with total mass one. -/
lemma integrate_loss_identity (J:ℕ) (w δ R lam M:ℝ) (e₀:Bool) (a:ℕ → ℕ) (n:ℕ)
    (C B:ℝ):
    (∑S∈omega w δ,probability w δ S*((if passed J w δ R lam M e₀ a (layerSample w δ S) n
      then Z J w δ R lam M e₀ a n S+C*trunc w δ R lam e₀ n S else 0)+B))=
    integral (probability w δ) (Event J w δ R lam M e₀ a n) (Z J w δ R lam M e₀ a n)+
      C*integral (probability w δ) (Event J w δ R lam M e₀ a n) (trunc w δ R lam e₀ n)+B:=by
  let T:=Event J w δ R lam M e₀ a n
  have he (S:Selection w):probability w δ S*((if passed J w δ R lam M e₀ a (layerSample w δ S) n
      then Z J w δ R lam M e₀ a n S+C*trunc w δ R lam e₀ n S else 0)+B)=
      ((if passed J w δ R lam M e₀ a (layerSample w δ S) n then probability w δ S*Z J w δ R lam M e₀ a n S else 0)+
      C*(if passed J w δ R lam M e₀ a (layerSample w δ S) n then probability w δ S*trunc w δ R lam e₀ n S else 0))+
      B*probability w δ S:=by
        by_cases hp:passed J w δ R lam M e₀ a (layerSample w δ S) n
        · simp only [ite_eq_left hp];ring
        · simp only [ite_eq_right hp,mul_zero,zero_add,add_zero];ring
  simp_rw [he,sum_add_distrib,←mul_sum,prob_normalized,mul_one,←sum_filter]
  rfl

/-- Actual integrated (1936) for a genuinely sampled prefix, including
only histories that survived the tests so far. -/
theorem integrated_step {δ:ℝ} (hδ:0 < δ) (hδ':δ < 1):
    ∀ᶠ w:ℝ in atTop,∀ (J:ℕ) (R lam M:ℝ) (e₀:Bool) (a:ℕ → ℕ) (n:ℕ),
      n  ≤  height w  →  0  ≤  M  → 
      (if e₀ then 2*DotJac20261227.DayThinActualRetention230.cutoffBeta w δ  ≤  R else DotJac20261227.DayThinActualRetention230.cutoffBeta w δ  ≤  R) → 
      let μ:=probability w δ
      let E₀:=Event J w δ R lam M e₀ a n
      integral μ E₀ (Z J w δ R lam M e₀ a (n+1))-3*M/w^6-
        (sieveA+1)*M*integral μ E₀ (trunc w δ R lam e₀ n)  ≤  integral μ E₀ (Z J w δ R lam M e₀ a n) := by
  filter_upwards [layer_1936 hδ hδ', DotJac20261227.DayThinRates230.actual_sampling_rates hδ hδ',
    eventually_gt_atTop (1:ℝ)] with w hstep hrate hw
  intro J R lam M e₀ a n hn hM hroot
  have hΔ:∀p∈testP w δ,1  ≤  Δ w p:=fun p hp=>(hrate p hp).2.2.2.2.2.1.le
  let a':ℕ → ℤ:=fun p=>(a p:ℤ)
  let C:ℝ:=(sieveA+1)*M
  let B:ℝ:=3*(M/w^6)
  let F (L:LayerSample w):ℝ:=if passed J w δ R lam M e₀ a L n then Zlayer J w δ R lam M e₀ a' L (n+1) else 0
  let G (L:LayerSample w):ℝ:=(if passed J w δ R lam M e₀ a L n then
      Zlayer J w δ R lam M e₀ a' L n+C*sPrime w (LAt w δ R lam e₀ L n) else 0)+B
  have hB:0  ≤  B:=by dsimp [B];positivity
  have hFull : (∑S∈omega w δ,probability w δ S*F (layerSample w δ S))  ≤ 
      ∑S∈omega w δ,probability w δ S*G (layerSample w δ S):=by
    rcases lt_or_eq_of_le hn with hlt|heq
    · let i:LayerIx w:=⟨n,hlt⟩
      refine integrate_conditional i F G ?_ ?_ (prob_coord hΔ) ?_
      · intro L L' he
        have hp:=passed_congr (J:=J) (δ:=δ) (R:=R) (lam:=lam) (M:=M) (e₀:=e₀) (a:=a)
          (n:=n) (fun j hj=>he j hj.le)
        have hz:=Zlayer_congr (J:=J) (δ:=δ) (R:=R) (lam:=lam) (M:=M) (e₀:=e₀) (a:=a')
          (n:=n+1) (fun j hj=>he j (by change j.val ≤ n;omega))
        unfold F
        rw [propext hp,hz]
      · intro L L' he
        unfold G
        rw [propext (passed_congr he),Zlayer_congr he,sPrime_congr he]
      · intro A hA
        let L:=layerSample w δ A
        have hpass (S:Finset ℕ):passed J w δ R lam M e₀ a (replaceLayer L i S) n ↔ passed J w δ R lam M e₀ a L n:=
          passed_congr (fun j hj=>replace_agree_before L i j S hj)
        change (∑S∈(testP w δ).powerset,weight (testP w δ) (fun p=>(Δ w p)⁻¹) S*F (replaceLayer L i S)) ≤ G L
        by_cases hp:passed J w δ R lam M e₀ a L n
        · have hF (S:Finset ℕ):F (replaceLayer L i S)=Zlayer J w δ R lam M e₀ a' (replaceLayer L i S) (n+1):=
            ite_eq_left ((hpass S).mpr hp)
          have hG:G L=Zlayer J w δ R lam M e₀ a' L n+C*sPrime w (LAt w δ R lam e₀ L n)+B:=by unfold G;rw [ite_eq_left hp]
          simp_rw [hF]
          rw [hG]
          have hwpass:Wpass J w δ R lam M e₀ a L n:=(hp.2 n le_rfl hn).1
          obtain ⟨hW,hWT⟩:=hwpass
          have hh:=hstep J R lam M e₀ a' L n hM hroot hW hWT
          have hS : (∑S∈(testP w δ).powerset,weight (testP w δ) (fun p=>(Δ w p)⁻¹) S*Zlayer J w δ R lam M e₀ a' (replaceLayer L i S) (n+1))=
              ∑S∈(testP w δ).powerset,weight (testP w δ) (fun p=>(Δ w p)⁻¹) S*
              (∑I∈GAt w δ R lam e₀ L n\LAt w δ R lam e₀ L n,∑p∈(row w δ R lam e₀ I).filter (fun p=>p∈S),ΔWeight w I*Δ w p*zList J w δ R M e₀ a' (I++[p])):=by
            apply sum_congr rfl
            intro S _
            congr 1
            exact next_Zlayer J e₀ a' L hlt S
          rw [hS]
          change (∑S∈(testP w δ).powerset,weight (testP w δ) (fun p=>(Δ w p)⁻¹) S*(∑I∈GAt w δ R lam e₀ L n\LAt w δ R lam e₀ L n,∑p∈(row w δ R lam e₀ I).filter (fun p=>p∈S),ΔWeight w I*Δ w p*zList J w δ R M e₀ a' (I++[p]))) -3*(M/w^6)-(sieveA+1)*M*sPrime w (LAt w δ R lam e₀ L n) ≤ Zlayer J w δ R lam M e₀ a' L n at hh
          dsimp only [B,C]
          linarith only [hh]
        · have hF (S:Finset ℕ):F (replaceLayer L i S)=0:=ite_eq_right (fun h=>hp ((hpass S).mp h))
          have hG:G L=B:=by unfold G;rw [ite_eq_right hp,zero_add]
          simp only [hF,hG,mul_zero,sum_const_zero]
          exact hB
    · subst n
      apply sum_le_sum
      intro S hS
      apply mul_le_mul_of_nonneg_left _ (actual_probability_nonneg hΔ S hS)
      let L:=layerSample w δ S
      unfold F G
      by_cases hp:passed J w δ R lam M e₀ a L (height w)
      · simp only [L,ite_eq_left hp,Zlayer_after_height]
        have hwpass:Wpass J w δ R lam M e₀ a L (height w):=(hp.2 _ le_rfl le_rfl).1
        obtain ⟨hW,hWT⟩:=hwpass
        have hh:=hstep J R lam M e₀ a' L (height w) hM hroot hW hWT
        have hEq:GAt w δ R lam e₀ L (height w)=LAt w δ R lam e₀ L (height w):=by
          apply Subset.antisymm _ (LAt_subset_GAt ..)
          intro I hI
          obtain ⟨hlen,⟨r,b,C,e,hpath⟩,hsel⟩:=mem_GAt.mp hI
          exact mem_LAt.mpr ⟨hlen,⟨r,b,C,e,hpath,fun _=>Or.inl hlen⟩,hsel⟩
        have hh' : -(3*(M/w^6))-(sieveA+1)*M*sPrime w (LAt w δ R lam e₀ L (height w)) ≤ Zlayer J w δ R lam M e₀ a' L (height w):=by simpa [hEq] using hh
        dsimp only [B,C]
        linarith only [hh']
      · simp only [L,ite_eq_right hp,zero_add]
        exact hB
  have hleft:=integral_event J w δ R lam M e₀ a n (fun L=>Zlayer J w δ R lam M e₀ a' L (n+1))
  change integral (probability w δ) (Event J w δ R lam M e₀ a n) (Z J w δ R lam M e₀ a (n+1))=_ at hleft
  have hright:=integrate_loss_identity J w δ R lam M e₀ a n C B
  change _  ≤  _ at hFull
  unfold F G at hFull
  rw [←hleft] at hFull
  change _ ≤ (∑S∈omega w δ,probability w δ S*((if passed J w δ R lam M e₀ a (layerSample w δ S) n then Z J w δ R lam M e₀ a n S+C*trunc w δ R lam e₀ n S else 0)+B)) at hFull
  rw [hright] at hFull
  dsimp only [C,B] at hFull
  dsimp only
  rw [show 3*M/w^6=3*(M/w^6) by ring]
  linarith only [hFull]

#print axioms actual_probability_nonneg
#print axioms prob_normalized
#print axioms integrated_step
end
end DotJac20261227.DayThinIntegrated231
