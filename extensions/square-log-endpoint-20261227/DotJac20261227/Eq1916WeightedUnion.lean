import DotJac20261227.Eq1916PrefixTail
import DotJac20261227.Eq1916WeightedCut
import DotJac20261227.Eq1916TailTransfer
namespace DotJac20261227.Eq1916WeightedUnion
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators
open OAI.Erdos970.NumberTheoryLean
open FiniteHistoryTransport FinitePathMeasures FinitePathGeometry TransitionKernels
open HarmonicWeightKernel ArrivalKernelGeometry RegeneratingInverseBands
open Eq1916PrefixTail Eq1916WeightedCut Eq1916TailRow Eq1916TailTransfer Eq1906PinnedWeights Eq1906Prefix
noncomputable section

theorem exact_joint_at {X:Type*} [MeasurableSpace X] (K:Kernel X X)
    [IsSFiniteKernel K] {a n:ℕ} (ha:a ≤ n) (root:Hist X 0)
    (A:Set (Hist X a)) (C:Set X) (hA:MeasurableSet A) (hC:MeasurableSet C) :
    pathKernel K n root ((histPrefix ha)⁻¹' A ∩ (last n)⁻¹' C)=
    ∫⁻ h in A, (K^(n-a)) (last a h) C ∂pathKernel K a root := by
  obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le ha
  rw [Nat.add_sub_cancel_left]
  exact exact_joint_mass K a m root A C hA hC

lemma gauge_gap_eq (r:ℝ) (hr:0<r) (z:CostState) :
    gapValue (Real.log r) z=phys r z.2 := by
  unfold gapValue phys
  rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hr]

lemma terminal_endpoint_le_tail (r:ℝ) (hr:0<r) (K S:ℝ) (N m:ℕ) (hm:m ≤ N)
    (z:CostState) :
    (harmonicKernel^m) z (terminal (Real.log r) K S) ≤ tailMass (evenFlag z.1) (stateRatio z.1) (phys r z.2) K S N := by
  rw [actual_endpoint_mass, gauge_gap_eq r hr z]
  have he:evenB z.1=evenFlag z.1:=by cases z.1 <;> rfl
  rw [he]
  cases m with
  | zero =>
    have hpr:0<phys r z.2:=mul_pos hr (Real.exp_pos _)
    have hsr:0<stateRatio z.1:=valid_pos (stateRatio_valid _)
    have hz:Eq1906Path.rawEndpointMass 0 (evenFlag z.1) (phys r z.2) (stateRatio z.1) K S =
      Eq1906.zeroStep (stateRatio z.1) (phys r z.2) K S := by
      simp [Eq1906Path.rawEndpointMass,Eq1906Path.pathIntegral,Eq1906.zeroStep,hpr.le,hsr,div_self hpr.ne']
    rw [hz,tailMass]
    exact le_add_right le_rfl
  | succ m =>
    exact (Finset.single_le_sum (f:=fun n=>Eq1906Path.rawEndpointMass (n+1) (evenFlag z.1) (phys r z.2)
      (stateRatio z.1) K S) (fun _ _=>zero_le) (Finset.mem_range.mpr hm)).trans (le_add_left le_rfl)

/-- Summing actual compact-cut histPrefix events and the exact endpoint continuation
pays only the number of possible cut positions. No probability of a terminal
event is divided out; the radius-square cancellation survives the union. -/
theorem weighted_union (s:State) (r K S T:ℝ) (hr:0<r) (hS:1 ≤ S)
    (hs0:if evenFlag s then (199/100:ℝ) ≤ stateRatio s else (99/100:ℝ) ≤ stateRatio s)
    (n N:ℕ) (hn:n ≤ N)
    (A:∀j:Fin (n+1),Set (Hist CostState j.val))
    (hA:∀j,MeasurableSet (A j))
    (hc:∀j h,h ∈ A j → stateRatio (last j.val h).1 ≤ T ∧
      ((199/100:ℝ) ≤ stateRatio (last j.val h).1 ∨ evenFlag (last j.val h).1=false))
    (q:ℝ≥0∞) (hq:∀j,finitePathMeasure s j.val (A j) ≤ q)
    (E:Set (Hist CostState n))
    (hcov:∀ᵐ h ∂pathKernel harmonicKernel n (fun _=>(s,0)),
      h ∈ E → ∃j:Fin (n+1),histPrefix (Nat.lt_succ_iff.mp j.isLt) h ∈ A j ∧
        last n h ∈ terminal (Real.log r) K S) :
    pathKernel harmonicKernel n (fun _=>(s,0)) E ≤ (n+1:ℕ)*(ENNReal.ofReal ((upperWeight/lowerWeight T)*((4*(N:ℝ)+1)*(K/r)^2*S))*q) := by
  let μ:=pathKernel harmonicKernel n (fun _=>(s,0))
  let C:=terminal (Real.log r) K S
  let U (j:Fin (n+1)):Set (Hist CostState n):=
    (histPrefix (Nat.lt_succ_iff.mp j.isLt))⁻¹' A j ∩ (last n)⁻¹' C
  let B:=ENNReal.ofReal ((upperWeight/lowerWeight T)*((4*(N:ℝ)+1)*(K/r)^2*S))*q
  have hU (j:Fin (n+1)):MeasurableSet (U j):=
    ((hA j).preimage (prefix_measurable _)).inter ((terminal_meas _ _ _).preimage (last_measurable n))
  have hrow (j:Fin (n+1)):μ (U j) ≤ B:=by
    dsimp only [U,μ]
    rw [exact_joint_at harmonicKernel _ _ _ _ (hA j) (terminal_meas _ _ _)]
    calc
      _ ≤ ∫⁻ h in A j,tailMass (evenFlag (last j.val h).1) (stateRatio (last j.val h).1)
        (phys r (last j.val h).2) K S N ∂pathKernel harmonicKernel j.val (fun _=>(s,0)) :=
        lintegral_mono (fun h=>terminal_endpoint_le_tail r hr K S N (n-j.val) ((Nat.sub_le _ _).trans hn) (last _ h))
      _ ≤ _ := (actual_weighted_cut s j.val N r K S T hr hS hs0 _ (hA j) (hc j)).trans
        (mul_le_mul_of_nonneg_left (hq j) zero_le)
  calc
    _ ≤ μ (⋃j,U j) := measure_mono_ae (by
      filter_upwards [hcov] with h hh
      intro he
      obtain ⟨j,hj,hC⟩:=hh he
      exact mem_iUnion.mpr ⟨j,hj,hC⟩)
    _ ≤ ∑'j,μ (U j) := measure_iUnion_le U
    _ = ∑j,μ (U j) := tsum_fintype _
    _ ≤ ∑_j:Fin (n+1),B := Finset.sum_le_sum (fun j _=>hrow j)
    _ = _ := by simp [B,nsmul_eq_mul]

end
end DotJac20261227.Eq1916WeightedUnion






