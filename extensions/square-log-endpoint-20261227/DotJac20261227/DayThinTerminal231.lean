import DotJac20261227.DayThinOneColumn231
import OAI.NumberTheory.Jacobsthal.Estimates.ReferenceWeightedQuadrature

open Real Filter Finset JacobsthalQueue.Cell JacobsthalQueue.FinalBridge226
open scoped Topology BigOperators
namespace DotJac20261227.DayThinTerminal231
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open BuchstabBridge LinearSieveFunctions NormalizedDeficits ReferenceDeviationMonotonicity
open DotJac20261227.DayThinRates230 DotJac20261227.DayThinActualRetention230 DotJac20261227.DayThinBetaIntervals230
open DotJac20261227.DayThinRetention230 DotJac20261227.DayThinTestingState231
open DotJac20261227.DayThinCutoffs170 DotJac20261227.DayActualMesh170
open DotJac20261227.DayOuterModel170 DotJac20261227.DayOuter1893
open DotJac20261227.DayTestingRecurrenceCore231 DotJac20261227.MorningBetaMesh170
open DotJac20261227.DayThinOneColumn231 DotJac20261227.DayInnerDefect1912
noncomputable section
open Classical

/-- The genuine reference model on the exact root/child admission
thresholds is nonnegative and uniformly bounded by the sieveA constant. -/
theorem kind_bounded {s:ℝ} {e:Bool} (hadm:if e then 2  ≤  s else 1  ≤  s) :
    0 ≤ kindF e s ∧ kindF e s ≤  sieveA := by
  cases e with
  | true =>
    have hs:2  ≤  s := hadm
    rw [kindF,ite_eq_left (by decide),ordinary_at_even hs]
    have hh:=lower_deficit_antitone hs
    unfold lowerDeficit at hh
    rw [f_initial sieveA (le_refl (2:ℝ))] at hh
    have hpos:= (deficits_pos (by linarith : (1:ℝ) ≤ s)).1
    unfold lowerDeficit at hpos
    constructor <;> linarith only [hh,hpos,sieveA_gt_two]
  | false =>
    have hs:1  ≤  s := hadm
    rw [kindF,ite_eq_right (by decide)]
    have hh:=upper_deficit_antitone (show (1:ℝ)∈Set.Ioi 0 by norm_num)
      (show s∈Set.Ioi 0 by show 0 < s;linarith) hs
    unfold upperDeficit at hh
    rw [F_initial sieveA (s:=1) (by norm_num) (by norm_num),div_one] at hh
    exact ⟨F_nonneg_actual (by linarith),by linarith⟩

theorem actual_reference_bound {δ:ℝ} (hδ:0 < δ) (hδ1:δ < 1) :
    ∀ᶠ w:ℝ in atTop,∀ (M R lam:ℝ) (e₀:Bool)
      (I:List ℕ) (r b C₀:ℝ) (e:Bool),
      0  ≤  M→ActualWalk w δ R lam e₀ I r b C₀ e→
      (if e₀ then 2*cutoffBeta w δ  ≤  R else cutoffBeta w δ  ≤  R)→
      let S:=I.toFinset
      let Q:=available w δ I
      let low:=cutoffLow w
      let κ:=beta E (log w) low
      let Rf:=stateRef w R
      0 ≤ ref M E (log w) κ low Rf S Q e ∧
        ref M E (log w) κ low Rf S Q e  ≤  sieveA*mass M S := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1,actual_sampling_rates hδ hδ1] with w hw hv1 hrate
  intro M R lam e₀ I r b C₀ e hM path hroot
  let v:=log w
  let S:=I.toFinset
  let Q:=available w δ I
  let low:=cutoffLow w
  let κ:=beta E v low
  let Rf:=stateRef w R
  have hv:=log_pos hw
  obtain ⟨hr,_,_,_⟩:=actual_state_fields path
  change Rf S Q e=r at hr
  have hQp:Q ⊆ testP w δ:=filter_subset _ _
  have hp:∀p∈low∪Q,p.Prime := by
    intro p h
    rcases mem_union.mp h with hl|hq
    · exact (Nat.mem_primesLE.mp hl).2
    · exact (hrate _ (hQp hq)).1
  have hκ:0 < κ:=one_div_pos.mpr (mul_pos (mul_pos E_pos hv)
    (product_pos (fun p hp'=>hp p (mem_union_left _ hp'))))
  have hb0:0 < beta E v (low∪Q):=one_div_pos.mpr (mul_pos (mul_pos E_pos hv) (product_pos hp))
  have hbEq := (source_testing_coordinates hw hv1 hδ.le path).1
  change beta E v (low∪Q)=b at hbEq
  have hb:0 < b:=hbEq ▸ hb0
  have hκb:κ  ≤  b:=by rw [←hbEq];exact beta_mono_actual hv (subset_union_left ..) hp
  have hc:∀p∈testP w δ,0  ≤  rate w p:=fun p hp=>(show 0  ≤  (1-δ)/2 by linarith).trans
    (hrate p hp).2.2.2.1
  have hadm := (walk_fields (betaMinus_monotone hv) (fun p hp=>root_beta_cap hv hp) hc hroot path).2.2.2.2.2.2
  have hd:if e then 2 ≤  r/b else 1 ≤  r/b:=by
    cases e with
    | true=>exact (le_div_iff₀ hb).mpr hadm
    | false=>exact (one_le_div hb).mpr (by simpa using hadm)
  obtain ⟨h0,h1⟩:=kind_bounded hd
  have hratio:0 ≤  κ/b ∧ κ/b ≤  1:=⟨div_nonneg hκ.le hb.le,(div_le_one hb).mpr hκb⟩
  have hmul:κ*(kindF e (r/b)/b)=(κ/b)*kindF e (r/b):=by ring
  have hmass:0 ≤ mass M S:=by unfold mass;positivity
  change 0 ≤ mass M S*JacobsthalQueue.Cell.C κ (kindF e) (Rf S Q e) (beta E v (low∪Q)) ∧
      mass M S*JacobsthalQueue.Cell.C κ (kindF e) (Rf S Q e) (beta E v (low∪Q))  ≤  sieveA*mass M S
  rw [hr,hbEq,JacobsthalQueue.Cell.C,hmul]
  have hB := calc
    κ/b*kindF e (r/b)  ≤  1*kindF e (r/b):=mul_le_mul_of_nonneg_right hratio.2 h0
    _ ≤  sieveA:=by simpa only [one_mul] using h1
  exact ⟨mul_nonneg hmass (mul_nonneg hratio.1 h0),
    (mul_le_mul_of_nonneg_left hB hmass).trans_eq (by ring)⟩

theorem actual_terminal {δ:ℝ} (hδ:0 < δ) (hδ1:δ < 1) :
    ∀ᶠ w:ℝ in atTop,∀ (J:ℕ) (a:ℕ→ℤ) (M R lam:ℝ) (e₀:Bool)
      (I:List ℕ) (r b C₀:ℝ) (e:Bool),
      0  ≤  M→ActualWalk w δ R lam e₀ I r b C₀ e→
      (if e₀ then 2*cutoffBeta w δ  ≤  R else cutoffBeta w δ  ≤  R)→
      let S:=I.toFinset
      let Q:=available w δ I
      let low:=cutoffLow w
      let κ:=beta E (log w) low
      let Rf:=stateRef w R
      (-(base J S low a+sieveA*mass M S)  ≤  discrepancy J low a M E (log w) κ Rf S Q e) := by
  filter_upwards [actual_reference_bound hδ hδ1] with w hh
  intro J a M R lam e₀ I r b C₀ e hM path hroot
  obtain ⟨h₀,h₁⟩:=hh M R lam e₀ I r b C₀ e hM path hroot
  exact terminal_unclipped J (cutoffLow w) (available w δ I) I.toFinset a M E (log w)
    (beta E (log w) (cutoffLow w)) (stateRef w R) e sieveA h₀ h₁

#print axioms kind_bounded
#print axioms actual_reference_bound
#print axioms actual_terminal
end
end DotJac20261227.DayThinTerminal231
