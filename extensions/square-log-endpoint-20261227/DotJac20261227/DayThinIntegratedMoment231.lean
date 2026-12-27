import DotJac20261227.DayThinIntegrated231

open Finset Real Filter
open scoped BigOperators Topology
namespace DotJac20261227.DayThinIntegratedMoment231
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open BuchstabBridge LinearSieveFunctions NormalizedDeficits
open DotJac20261227.DayThinPassing231 DotJac20261227.DayThinLayer231
open DotJac20261227.DayThinActualFamily231 DotJac20261227.DayThinObservables231
open DotJac20261227.DayThinNextExpectation231 DotJac20261227.DayThinPrefixLaw231
open DotJac20261227.DayThinSecondMoment231 DotJac20261227.DayThinMomentRows231
open DotJac20261227.DayThinIntegrated231
open DotJac20261227.Eq1946ActualSchemeFinite (height testP Δ x)
open DotJac20261227.DayBernoulli231 DotJac20261227.DayFirstFailure231
noncomputable section
open Classical

/-- Actual integrated conditional second moment. The passed event only
uses already-sampled layers, so the upper bound cannot be weakened by
selecting the failed future. The true h+1 layer is identically zero. -/
theorem integrated_moment {δ:ℝ} (hδ:0 < δ) (hδ':δ < 1):
    ∀ᶠ w:ℝ in atTop,∀ (J:ℕ) (R lam M:ℝ) (e₀:Bool) (a:ℕ → ℕ) (n:ℕ),
      n  ≤  height w  →  0  ≤  M  →  (∀p∈testP w δ,a p < p)  → 
      (if e₀ then 2*DotJac20261227.DayThinActualRetention230.cutoffBeta w δ  ≤  R else DotJac20261227.DayThinActualRetention230.cutoffBeta w δ  ≤  R) → 
      integral (probability w δ) (Event J w δ R lam M e₀ a n)
        (fun S=>(Z J w δ R lam M e₀ a (n+1) S)^2)  ≤ 
          (12*(1+sieveA^2))*M^2*w^42 := by
  filter_upwards [actual_layer_1937 hδ hδ',DotJac20261227.DayThinRates230.actual_sampling_rates hδ hδ',eventually_gt_atTop (1:ℝ)] with w hmoment hrate hw
  intro J R lam M e₀ a n hn hM ha hroot
  let a':ℕ → ℤ:=fun p=>(a p:ℤ)
  let B:ℝ:=12*(1+sieveA^2)*M^2*w^42
  have hB:0  ≤  B:=by dsimp [B];positivity
  have hΔ:∀p∈testP w δ,1  ≤  Δ w p:=fun p hp=>(hrate p hp).2.2.2.2.2.1.le
  rcases lt_or_eq_of_le hn with hlt|heq
  · let i:LayerIx w:=⟨n,hlt⟩
    let F (L:LayerSample w):ℝ:=if passed J w δ R lam M e₀ a L n then (Zlayer J w δ R lam M e₀ a' L (n+1))^2 else 0
    have hfull:(∑S∈omega w δ,probability w δ S*F (layerSample w δ S))  ≤ 
        ∑S∈omega w δ,probability w δ S*B:=by
      refine integrate_conditional i F (fun _=>B) ?_ (by intros;rfl) (prob_coord hΔ) ?_
      · intro L L' he
        unfold F
        rw [propext (passed_congr (fun j hj=>he j hj.le)),
          Zlayer_congr (fun j hj=>he j (by change j.val ≤ n;omega))]
      · intro A hA
        let L:=layerSample w δ A
        have hpass (S:Finset ℕ):passed J w δ R lam M e₀ a (replaceLayer L i S) n ↔ passed J w δ R lam M e₀ a L n:=
          passed_congr (fun j hj=>replace_agree_before L i j S hj)
        change (∑S∈(testP w δ).powerset,weight (testP w δ) (fun p=>(Δ w p)⁻¹) S*F (replaceLayer L i S)) ≤ B
        by_cases hp:passed J w δ R lam M e₀ a L n
        · have hF (S:Finset ℕ):F (replaceLayer L i S)=(Zlayer J w δ R lam M e₀ a' (replaceLayer L i S) (n+1))^2 := ite_eq_left ((hpass S).mpr hp)
          simp_rw [hF]
          have hQ:=passed_past_group i (mem_powerset.mp hA) hp
          have hW:Wpass J w δ R lam M e₀ a L n:=(hp.2 n le_rfl hn).1
          have hH:Hpass J w δ R lam M e₀ a L n:=(hp.2 n le_rfl hn).2 hlt
          exact hmoment J R lam M e₀ a' L n hlt hM hroot
            (fun j=>layerSample_subset w δ A j) hQ hW.1
            (fun t ht=>hH t ht (a t) (ha t ht))
        · have hF (S:Finset ℕ):F (replaceLayer L i S)=0:=ite_eq_right (fun h=>hp ((hpass S).mp h))
          simp only [hF,mul_zero,sum_const_zero]
          exact hB
    rw [←sum_mul,prob_normalized,one_mul] at hfull
    have hh:=integral_event J w δ R lam M e₀ a n (fun L=>(Zlayer J w δ R lam M e₀ a' L (n+1))^2)
    change integral (probability w δ) (Event J w δ R lam M e₀ a n) (fun S=>(Z J w δ R lam M e₀ a (n+1) S)^2)=_ at hh
    unfold F at hfull
    rw [←hh] at hfull
    exact hfull
  · subst n
    unfold integral Z
    simp only [Zlayer_after_height,zero_pow (by decide : 2≠0),mul_zero,sum_const_zero]
    exact hB

#print axioms integrated_moment
end
end DotJac20261227.DayThinIntegratedMoment231
