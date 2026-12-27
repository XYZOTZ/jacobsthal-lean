import DotJac20261227.Eq1916PathCells

namespace DotJac20261227.Eq1916WordRows
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators
open OAI.Erdos970.NumberTheoryLean
open FiniteHistoryTransport FinitePathMeasures FinitePathGeometry TransitionKernels
open HarmonicWeightKernel HarmonicKernelDensities ArrivalKernelGeometry RegeneratingInverseBands
open Eq1916ActualRow Eq1916PathCells
noncomputable section

def bit : State → Bool := Sum.elim (fun _=>true) (fun _=>false)
def bitAt (e:Bool) : ℕ → Bool
  | 0=>e
  | n+1=>!(bitAt e n)
lemma bit_meas : Measurable bit := measurable_const.sumElim measurable_const

theorem step_flip (z:CostState) : ∀ᵐ y ∂harmonicKernel z,bit y.1 = !(bit z.1) := by
  have hm: MeasurableSet {y:CostState | bit y.1 = !(bit z.1)} :=
    measurableSet_eq_fun (bit_meas.comp measurable_fst) measurable_const
  rcases z with ⟨s|s,T⟩
  · rw [harmonic_even_measure,ae_map_iff (evenUpdateReal_measurable T).aemeasurable hm]
    exact Filter.Eventually.of_forall (fun _ => rfl)
  · rw [harmonic_odd_measure,ae_map_iff (oddUpdateReal_measurable T).aemeasurable hm]
    exact Filter.Eventually.of_forall (fun _ => rfl)

def cells (v:ℝ) (a b:ℕ → ℝ) (i:ℕ) : Set CostState := (currentExponent v) ⁻¹' Ioc (a i) (b i)
lemma cells_meas (v:ℝ) (a b:ℕ → ℝ) (i:ℕ):MeasurableSet (cells v a b i):=
  currentExponent_measurable v measurableSet_Ioc

private theorem word_support_meas (v:ℝ) (a b:ℕ → ℝ) (root:Hist CostState 0) (n:ℕ) :
    MeasurableSet {h:Hist CostState n |
        bit (last n h).1=bitAt (bit (last 0 root).1) n ∧
        (h ∈ word (cells v a b) n →
         gapValue v (last 0 root)-∑i ∈ Finset.range n,b i ≤ gapValue v (last n h))} := by
  apply MeasurableSet.inter
  · exact measurableSet_eq_fun ((bit_meas.comp measurable_fst).comp (last_measurable _)) measurable_const
  · have hh:=measurable_word (cells_meas v a b) n
    have hp:=measurableSet_le (f:=fun _ : Hist CostState n =>
      gapValue v (last 0 root)-∑ i ∈ Finset.range n,b i) measurable_const
      ((gapValue_measurable v).comp (last_measurable _))
    have hEq : {h:Hist CostState n | h ∈ word (cells v a b) n →
      gapValue v (last 0 root)-∑i ∈ Finset.range n,b i ≤ gapValue v (last n h)} =
      (word (cells v a b) n)ᶜ ∪ {h:Hist CostState n |
      gapValue v (last 0 root)-∑i ∈ Finset.range n,b i ≤ gapValue v (last n h)} := by
        ext h; simp [imp_iff_not_or]
    exact (congrArg MeasurableSet hEq).mpr (hh.compl.union hp)

/-- Exact conservation along the true harmonic transitions gives a
deterministic residual lower bound throughout the selected full rectangles. -/
theorem word_support (v:ℝ) (a b:ℕ → ℝ) (root:Hist CostState 0) (n:ℕ) :
    ∀ᵐ h ∂pathKernel harmonicKernel n root,
    bit (last n h).1=bitAt (bit (last 0 root).1) n ∧
    (h ∈ word (cells v a b) n → gapValue v (last 0 root)-∑i ∈ Finset.range n,b i ≤ gapValue v (last n h)) := by
  induction n with
  | zero =>
    simp only [pathKernel,Kernel.partialTraj_self,Kernel.id_apply]
    apply (ae_dirac_iff (word_support_meas v a b root 0)).mpr
    simp [bitAt]
  | succ n ih =>
    have hP:=word_support_meas v a b root (n+1)
    apply ae_pathKernel_succ harmonicKernel n root hP
    filter_upwards [ih] with h hh
    filter_upwards [step_flip (last n h),harmonicKernel_gap_flow v (last n h)] with x hbit hgap
    rw [extend_last]
    refine ⟨by rw [hbit,hh.1];rfl,?_⟩
    intro hx
    obtain ⟨hp,hx⟩:= (extend_mem_word _ n h x).mp hx
    have he:currentExponent v x ≤ b n:=hx.2
    have hl:=hh.2 hp
    rw [Finset.sum_range_succ]
    linarith

/-- Full original ordered rectangles cost exactly the product of the
reciprocal interval volumes under the finite harmonic law. No independence,
no assumed prime/continuous coupling, and odd/even admission is kept
separate. The lower bound on the pre-step physical radius is computed
from the actual upper endpoints of earlier cells. -/
theorem harmonic_word_mass (v:ℝ) (a b:ℕ → ℝ) (root:Hist CostState 0) (N:ℕ)
    (hp:∀j<N,0<a j ∧ a j ≤ b j) (hf:b 0 ≤ currentExponent v (last 0 root))
    (ho:∀j,j+1<N → b (j+1) ≤ a j)
    (hodd:∀j<N,bitAt (bit (last 0 root).1) j=false → 3*b j ≤ gapValue v (last 0 root)-∑i ∈ Finset.range j,b i) :
    pathKernel harmonicKernel N root (word (cells v a b) N)=
      ∏j ∈ Finset.range N,ENNReal.ofReal (Real.log (b j)-Real.log (a j)) := by
  apply word_mass harmonicKernel root _ (cells_meas v a b)
  intro j hj
  have hpre : ∀ᵐ h ∂pathKernel harmonicKernel j root,
      h ∈ word (cells v a b) j → b j ≤ currentExponent v (last j h) := by
    cases j with
    | zero =>
      simp only [pathKernel,Kernel.partialTraj_self,Kernel.id_apply]
      have hP : MeasurableSet {h:Hist CostState 0 | h ∈ word (cells v a b) 0 → b 0 ≤ currentExponent v (last 0 h)} := by
        simpa [word] using (measurableSet_le (f:=fun _ : Hist CostState 0 => b 0) measurable_const ((currentExponent_measurable v).comp (last_measurable 0)))
      apply (ae_dirac_iff hP).mpr
      intro _;exact hf
    | succ k =>
      exact Filter.Eventually.of_forall (fun h hh =>
        (ho k hj).trans (show a k<currentExponent v (last (k+1) h) from hh.2.1).le)
  filter_upwards [word_support v a b root j,hpre] with h hh hprev
  intro hword
  have hpr:=hprev hword
  obtain ⟨ha,hab⟩:=hp j hj
  rcases hx : last j h with ⟨s|s,T⟩
  · rw [hx] at hpr
    exact even_cell s ha hab hpr
  · have hps:bitAt (bit (last 0 root).1) j=false:=hh.1.symm.trans (by rw [hx];rfl)
    have hrem := (hodd j hj hps).trans (hh.2 hword)
    rw [hx] at hpr hrem
    exact odd_cell s ha hab hpr hrem
end
end DotJac20261227.Eq1916WordRows




