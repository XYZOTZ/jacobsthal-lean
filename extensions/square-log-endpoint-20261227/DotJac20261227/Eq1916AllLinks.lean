import DotJac20261227.Eq1916HarmonicHistory
namespace DotJac20261227.Eq1916AllLinks
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open OAI.Erdos970.NumberTheoryLean
open FiniteHistoryTransport FinitePathMeasures FinitePathGeometry TransitionKernels
open HarmonicWeightKernel ArrivalKernelGeometry RegeneratingInverseBands
noncomputable section

def atIdx {X:Type*} {n:ℕ} (h:Hist X n) (j:ℕ) (hj:j ≤ n):X :=
  h ⟨j,Finset.mem_Iic.mpr hj⟩
def linked {X:Type*} (R:Set (X×X)) (n:ℕ) : Set (Hist X n) :=
  {h | ∀i:Fin n,(atIdx h i.val i.isLt.le,atIdx h (i.val+1) i.isLt) ∈ R}

lemma linked_meas {X:Type*} [MeasurableSpace X] {R:Set (X×X)}
    (hR:MeasurableSet R) (n:ℕ) : MeasurableSet (linked R n) := by
  unfold linked
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter (fun i => hR.preimage
    ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))

lemma atIdx_extend {X:Type*} [MeasurableSpace X] {n j:ℕ} (hj:j ≤ n)
    (h:Hist X n) (x:X) : atIdx (extend n h x) j (hj.trans n.le_succ)=atIdx h j hj :=
  extend_previous n h x ⟨j,Finset.mem_Iic.mpr hj⟩

lemma linked_extend {X:Type*} [MeasurableSpace X] (R:Set (X×X)) (n:ℕ)
    (h:Hist X n) (x:X) (hp:h ∈ linked R n) (ht:(last n h,x) ∈ R) :
    extend n h x ∈ linked R (n+1) := by
  intro i
  by_cases hi:i.val<n
  · rw [atIdx_extend hi.le,atIdx_extend hi]
    exact hp ⟨i,hi⟩
  · have he:i.val=n:=by omega
    have p : atIdx (extend n h x) i.val i.isLt.le=last n h := by
      simp only [he]
      exact atIdx_extend le_rfl h x
    have q : atIdx (extend n h x) (i.val+1) i.isLt=x := by
      simp only [he]
      exact extend_last n h x
    erw [p,q]
    exact ht

/-- All actual transitions satisfy any actual a.e. one-step Borel relation,
simultaneously at all prefixes of the finite history. -/
theorem all_actual_links {X:Type*} [MeasurableSpace X] (K:Kernel X X)
    [IsSFiniteKernel K] (root:Hist X 0) {R:Set (X×X)} (hR:MeasurableSet R)
    (hstep:∀z,∀ᵐ y ∂K z,(z,y) ∈ R) (n:ℕ) :
    ∀ᵐ h ∂pathKernel K n root,h ∈ linked R n := by
  induction n with
  | zero => exact Filter.Eventually.of_forall (fun _ i => Fin.elim0 i)
  | succ n ih =>
    apply ae_pathKernel_succ K n root (linked_meas hR _)
    filter_upwards [ih] with h hh
    filter_upwards [hstep (last n h)] with x hx
    exact linked_extend R n h x hh hx

/-- At every physical step simultaneously, y consumes exactly its own true
prime exponent; the endpoint identity is never substituted for a prefix one. -/
theorem all_mass_flow (v:ℝ) (root:Hist CostState 0) (n:ℕ) :
    ∀ᵐ h ∂pathKernel harmonicKernel n root,∀i:Fin n,
      gapValue v (atIdx h i.val i.isLt.le)=gapValue v (atIdx h (i.val+1) i.isLt)+
        currentExponent v (atIdx h (i.val+1) i.isLt) := by
  let R:Set (CostState×CostState) := {p | gapValue v p.1=gapValue v p.2+currentExponent v p.2}
  have hm:MeasurableSet R:=measurableSet_eq_fun ((gapValue_measurable v).comp measurable_fst)
    (((gapValue_measurable v).add (currentExponent_measurable v)).comp measurable_snd)
  exact all_actual_links harmonicKernel root hm (harmonicKernel_gap_flow v) n

end
end DotJac20261227.Eq1916AllLinks



