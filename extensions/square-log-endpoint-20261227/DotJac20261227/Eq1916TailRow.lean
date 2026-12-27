import DotJac20261227.Eq1906Path
import OAI.NumberTheory.Jacobsthal.Probability.ArrivalKernelGeometry

namespace DotJac20261227.Eq1916TailRow
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open OAI.Erdos970.NumberTheoryLean
open FiniteHistoryTransport FinitePathMeasures FinitePathGeometry TransitionKernels
open HarmonicWeightKernel HarmonicKernelDensities ArrivalKernelGeometry RegeneratingInverseBands
open OAI.Erdos970.Erdos970Dependency.OrdinaryKernelInvariance OAI.Erdos970.Erdos970Dependency.StateKernelInvariance
noncomputable section

def evenB : State → Bool := Sum.elim (fun _=>true) (fun _=>false)
def upd : CostState → ℝ → CostState
  | (.inl _,T) => evenUpdateReal T
  | (.inr _,T) => oddUpdateReal T

lemma cutoff_eq (z:CostState) :
    Eq1906Path.cutoff (!(evenB z.1)) (stateRatio z.1)=minRatio (stateSide z.1) (stateRatio z.1) := by
  rcases z with ⟨s|s,T⟩ <;> rfl

lemma harmonic_rows (z:CostState) {F:CostState → ℝ≥0∞} (hF:Measurable F) :
    (∫⁻ y,F y ∂harmonicKernel z)=∫⁻ t:ℝ,
      harmonicRatioDensity (stateSide z.1) (stateRatio z.1) t*F (upd z t) := by
  rcases z with ⟨s|s,T⟩
  · exact harmonic_even_joint_lintegral s T hF
  · exact harmonic_odd_joint_lintegral s T hF

lemma on_support (v:ℝ) (z:CostState) {t:ℝ}
    (ht:minRatio (stateSide z.1) (stateRatio z.1) ≤ t) :
    0<t ∧ evenB (upd z t).1 = !(evenB z.1) ∧ stateRatio (upd z t).1=t ∧
    gapValue v (upd z t)=gapValue v z*t/(t+1) := by
  have hm:=valid_next (stateRatio_valid z.1) ht
  have ht':=valid_pos hm
  refine ⟨ht',?_,?_,?_⟩
  · rcases z with ⟨s|s,T⟩ <;> rfl
  · rcases z with ⟨s|s,T⟩
    · exact max_eq_right hm
    · exact max_eq_right hm
  · rcases z with ⟨s|s,T⟩
    · have hz:=gapValue_update v ((.inl s,T):CostState) (.inr (oddLift t))
      change Real.exp (v-(T+cost (max (95/100) t)))=
        Real.exp (v-T)*max (95/100) t/(max (95/100) t+1) at hz
      change Real.exp (v-(T+cost t))=Real.exp (v-T)*t/(t+1)
      simpa only [max_eq_right (show (95/100:ℝ) ≤ t from hm)] using hz
    · have hz:=gapValue_update v ((.inr s,T):CostState) (.inl (evenLift t))
      change Real.exp (v-(T+cost (max (198/100) t)))=
        Real.exp (v-T)*max (198/100) t/(max (198/100) t+1) at hz
      change Real.exp (v-(T+cost t))=Real.exp (v-T)*t/(t+1)
      simpa only [max_eq_right (show (198/100:ℝ) ≤ t from hm)] using hz

/-- Exact conjugation of the original harmonic row to the raw endpoint
density of (1906) by the square of the *physical radius*. -/
theorem row_square (v:ℝ) (z:CostState) (t:ℝ) :
    harmonicRatioDensity (stateSide z.1) (stateRatio z.1) t *
        ENNReal.ofReal (1/(gapValue v (upd z t))^2) =
    ENNReal.ofReal (1/(gapValue v z)^2) *
      Eq1906Path.kernel (!(evenB z.1)) (stateRatio z.1) t := by
  by_cases ht:minRatio (stateSide z.1) (stateRatio z.1) ≤ t
  · obtain ⟨hp,_,_,he⟩:=on_support v z ht
    rw [harmonicRatioDensity,indicator_of_mem (show t ∈ Ici _ from ht),Eq1906Path.kernel,
      cutoff_eq,ite_eq_left ht,he,Eq1906.w,Eq1906.W]
    rw [←ENNReal.ofReal_mul (by positivity : 0 ≤ 1/(t+1)),←ENNReal.ofReal_mul (by positivity : 0 ≤ 1/(gapValue v z)^2)]
    congr 1
    have hr:0<gapValue v z:=Real.exp_pos _
    have hden:0<t+1:=by linarith
    field_simp
  · simp [harmonicRatioDensity,Eq1906Path.kernel,cutoff_eq,ht]
end
end DotJac20261227.Eq1916TailRow






