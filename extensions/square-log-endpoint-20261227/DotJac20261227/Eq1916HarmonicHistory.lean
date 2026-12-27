import OAI.NumberTheory.Jacobsthal.Probability.ArrivalKernelGeometry
import DotJac20261227.Eq1906PinnedWeights
import DotJac20261227.Eq1916FiniteWindow

namespace DotJac20261227.Eq1916HarmonicHistory
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open OAI.Erdos970.NumberTheoryLean
open FiniteHistoryTransport FinitePathMeasures FinitePathGeometry TransitionKernels
open KernelWeightTransform HarmonicWeightKernel
open OAI.Erdos970.Erdos970Dependency.MarkedVisits
noncomputable section

/-- Endpoint conjugation holds for *every measurable payoff on the entire
finite history*, not just for functions of the endpoint; telescopes without
conditioning the intermediate canonical transitions on future arrival. -/
theorem whole_history_conjugation {X:Type*} [MeasurableSpace X]
    (K:Kernel X X) [IsSFiniteKernel K] (W:PositiveWeight X) (n:ℕ) (root:Hist X 0)
    {F:Hist X n→ℝ≥0∞} (hm:Measurable F) :
    (∫⁻ h,F h ∂pathKernel (conjugate K W) n root) =
    ∫⁻ h,(W (last n h)/W (last 0 root))*F h ∂pathKernel K n root := by
  induction n with
  | zero =>
    simp only [pathKernel,Kernel.partialTraj_self,Kernel.id_apply]
    have h0 : Measurable (fun h:Hist X 0 => (W (last 0 h)/W (last 0 root))*F h) :=
      ((W.measurable_value.comp (last_measurable 0)).div measurable_const).mul hm
    rw [lintegral_dirac' _ hm,lintegral_dirac' root h0,
      ENNReal.div_self (W.ne_zero _) (W.ne_top _),one_mul]
  | succ n ih =>
    have hweighted : Measurable (fun h:Hist X (n+1) => (W (last _ h)/W (last 0 root))*F h) :=
      ((W.measurable_value.comp (last_measurable _)).div measurable_const).mul hm
    rw [lintegral_pathKernel_succ _ _ _ hm,lintegral_pathKernel_succ _ _ _ hweighted]
    let G : Hist X n→ℝ≥0∞ := fun h => ∫⁻ x,F (extend n h x) ∂conjugate K W (last n h)
    have hG : Measurable G := by
      have hg : Measurable (Function.uncurry (fun h:Hist X n => fun x:X => F (extend n h x))) :=
        hm.comp (extend_measurable n)
      simpa only [G,pastKernel,Kernel.comap_apply] using
        (hg.lintegral_kernel_prod_right (κ:=pastKernel (conjugate K W) n))
    rw [ih hG]
    apply lintegral_congr
    intro h
    have hx:Measurable (fun x:X => F (extend n h x)) :=
      hm.comp ((extend_measurable n).comp measurable_prodMk_left)
    dsimp only [G]
    rw [conjugate_lintegral K W _ hx,←lintegral_const_mul' _ _ (ratio_ne_top W _ _)]
    apply lintegral_congr
    intro x
    rw [←mul_assoc,ratio_cocycle,extend_last]

/-- Canonical path measure from the original state, including every cost
and history coordinate, on the right. -/
theorem actual_harmonic_history (s:State) (n:ℕ) {F:Hist CostState n→ℝ≥0∞}
    (hm:Measurable F) :
    (∫⁻ h,F h ∂pathKernel harmonicKernel n (fun _ => (s,0))) =
    ∫⁻ h,(harmonicWeight (last n h)/harmonicWeight (s,0))*F h ∂finitePathMeasure s n :=
  whole_history_conjugation costKernel harmonicWeight n (fun _ => (s,0)) hm

/-- Original fixed-horizon harmonic history with arbitrary measurable
prefix cut, weighted by a measurable upper envelope. -/
theorem event_harmonic_domination (s:State) (n:ℕ) (A:Set (Hist CostState n))
    (hA:MeasurableSet A) (H U:Hist CostState n→ℝ≥0∞) (hU:Measurable U) (M:ℝ≥0∞)
    (hHU:∀ h∈A,H h≤U h)
    (hmax:∀ h∈A,(harmonicWeight (last n h)/harmonicWeight (s,0))*U h≤M) :
    (∫⁻ h in A,H h ∂pathKernel harmonicKernel n (fun _ => (s,0))) ≤ M*(finitePathMeasure s n A) := by
  calc
    _ ≤ ∫⁻ h in A,U h ∂pathKernel harmonicKernel n (fun _ => (s,0)) :=
      setLIntegral_mono' hA hHU
    _ = ∫⁻ h,(harmonicWeight (last n h)/harmonicWeight (s,0))*A.indicator U h ∂finitePathMeasure s n := by
      rw [←lintegral_indicator hA,actual_harmonic_history _ _ (hU.indicator hA)]
    _ ≤ ∫⁻ h,A.indicator (fun _ => M) h ∂finitePathMeasure s n := by
      apply lintegral_mono
      intro h
      by_cases hh:h∈A
      · simpa [hh] using hmax h hh
      · simp [hh]
    _ = _ := by rw [lintegral_indicator hA]; simp
end
end DotJac20261227.Eq1916HarmonicHistory