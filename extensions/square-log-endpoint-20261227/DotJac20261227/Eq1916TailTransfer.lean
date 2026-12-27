import DotJac20261227.Eq1916TailRow
import DotJac20261227.Eq1906Prefix

namespace DotJac20261227.Eq1916TailTransfer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators
open OAI.Erdos970.NumberTheoryLean
open FiniteHistoryTransport FinitePathMeasures FinitePathGeometry TransitionKernels
open HarmonicWeightKernel HarmonicKernelDensities ArrivalKernelGeometry RegeneratingInverseBands
open Eq1916TailRow
noncomputable section

def gauge (r:ℝ):ℝ≥0∞ := ENNReal.ofReal (1/r^2)
def lifted (v:ℝ) (F:ℝ×ℝ → ℝ≥0∞) (z:CostState) :=
  gauge (gapValue v z)*F (gapValue v z,stateRatio z.1)
lemma lifted_meas (v:ℝ) {F:ℝ×ℝ → ℝ≥0∞} (hF:Measurable F) : Measurable (lifted v F) := by
  have hg := gapValue_measurable v
  exact (ENNReal.measurable_ofReal.comp (measurable_const.div (hg.pow_const 2))).mul
    (hF.comp (hg.prodMk (stateRatio_measurable.comp measurable_fst)))

/-- Exact transfer from the original harmonic n-step endpoint kernel to the
paper's scalar raw n-step path integral. Both directions telescope on the
actual incoming physical radius, for arbitrary measurable terminal payoff. -/
theorem canonical_gauge (v:ℝ) {F:ℝ×ℝ → ℝ≥0∞} (hF:Measurable F) (n:ℕ) (z:CostState) :
    (∫⁻ y,lifted v F y ∂(harmonicKernel^n) z)=gauge (gapValue v z)*
    Eq1906Path.pathIntegral n (evenB z.1) (gapValue v z) (stateRatio z.1) (fun r t=>F (r,t)) := by
  have hM:=lifted_meas v hF
  induction n generalizing z with
  | zero =>
    change (∫⁻ y,lifted v F y ∂Kernel.id z)=_
    rw [Kernel.id_apply,lintegral_dirac' z hM]
    rfl
  | succ n ih =>
    have hK:harmonicKernel^(n+1)=(harmonicKernel^n) ∘ₖ harmonicKernel:=pow_succ _ _
    let G (y:CostState):=∫⁻ x,lifted v F x ∂(harmonicKernel^n) y
    have hG:Measurable G:=hM.lintegral_kernel
    rw [hK,Kernel.lintegral_comp _ _ _ hM]
    change (∫⁻ y,G y ∂harmonicKernel z)=_
    rw [harmonic_rows z hG,Eq1906Path.pathIntegral,
      ←lintegral_const_mul' (gauge (gapValue v z)) _ (show gauge (gapValue v z) ≠ ∞ from ENNReal.ofReal_ne_top)]
    apply lintegral_congr
    intro t
    dsimp only [G]
    rw [ih,←mul_assoc]
    change (harmonicRatioDensity _ _ t*ENNReal.ofReal (1/(gapValue v (upd z t))^2))*_ = _
    rw [row_square, mul_assoc]
    by_cases ht:minRatio (stateSide z.1) (stateRatio z.1) ≤ t
    · obtain ⟨_,he,hs,hr⟩:=on_support v z ht
      rw [he,hs,hr]
      rfl
    · simp [Eq1906Path.kernel,cutoff_eq,ht]

def terminal (v K S:ℝ) : Set CostState := {z | gapValue v z ≤ K ∧ stateRatio z.1 ≤ S}
lemma terminal_meas (v K S:ℝ):MeasurableSet (terminal v K S) :=
  (measurableSet_le (gapValue_measurable v) measurable_const).inter
    (measurableSet_le (stateRatio_measurable.comp measurable_fst) measurable_const)

theorem actual_endpoint_mass (v K S:ℝ) (n:ℕ) (z:CostState) :
    (harmonicKernel^n) z (terminal v K S) =
      Eq1906Path.rawEndpointMass n (evenB z.1) (gapValue v z) (stateRatio z.1) K S := by
  let r:=gapValue v z
  have hr:0<r:=Real.exp_pos _
  let C:Set (ℝ×ℝ):={p | (0 ≤ p.1 ∧ p.1 ≤ K) ∧ (0<p.2 ∧ p.2 ≤ S)}
  have hC:MeasurableSet C:=((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst measurable_const)).inter
    ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_const))
  let F (p:ℝ×ℝ) := C.indicator (fun p => ENNReal.ofReal ((p.1/r)^2)) p
  have hF:Measurable F := (ENNReal.measurable_ofReal.comp ((measurable_fst.div measurable_const).pow_const 2)).indicator hC
  have hfun : (fun x t=>F (x,t))=(fun x t=>if 0 ≤ x ∧ x ≤ K ∧ 0<t ∧ t ≤ S then ENNReal.ofReal ((x/r)^2) else 0) := by
    funext x t; simp [F,C,Set.indicator,and_assoc]
  have hh:=canonical_gauge v hF n z
  rw [hfun] at hh
  have hl:lifted v F=fun y=>gauge r*(terminal v K S).indicator (fun _=>1) y := by
    funext y
    have hG:0<gapValue v y:=Real.exp_pos _
    have hR:0<stateRatio y.1:=valid_pos (stateRatio_valid y.1)
    by_cases hy:y ∈ terminal v K S
    · have hy':(gapValue v y,stateRatio y.1) ∈ C:=⟨⟨hG.le,hy.1⟩,⟨hR,hy.2⟩⟩
      simp only [lifted,F,indicator_of_mem hy',indicator_of_mem hy,mul_one,gauge]
      rw [←ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    · have hy':(gapValue v y,stateRatio y.1) ∉ C:=fun hc=>hy ⟨hc.1.2,hc.2.2⟩
      simp [lifted,F,hy',hy]
  rw [hl] at hh
  change (∫⁻ y,gauge r*(terminal v K S).indicator (1:CostState → ℝ≥0∞) y ∂(harmonicKernel^n) z)=_ at hh
  rw [lintegral_const_mul' (gauge r) _ (show gauge r ≠ ∞ from ENNReal.ofReal_ne_top),lintegral_indicator_one (terminal_meas v K S)] at hh
  exact (ENNReal.mul_right_inj (show gauge r ≠ 0 by unfold gauge; positivity) ENNReal.ofReal_ne_top).mp hh

end
end DotJac20261227.Eq1916TailTransfer




