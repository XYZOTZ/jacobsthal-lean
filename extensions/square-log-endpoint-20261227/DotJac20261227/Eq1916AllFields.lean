import DotJac20261227.Eq1916AllLinks
import DotJac20261227.Eq1916WordRows
namespace DotJac20261227.Eq1916AllFields
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators
open OAI.Erdos970.NumberTheoryLean
open FiniteHistoryTransport FinitePathMeasures FinitePathGeometry TransitionKernels
open HarmonicWeightKernel ArrivalKernelGeometry RegeneratingInverseBands
open Eq1916AllLinks Eq1916WordRows
noncomputable section

def atTotal {X:Type*} {n:ℕ} (h:Hist X n) (j:ℕ):X :=
  if hj:j ≤ n then atIdx h j hj else last n h
lemma atTotal_eq {X:Type*} {n j:ℕ} (h:Hist X n) (hj:j ≤ n) :
    atTotal h j=atIdx h j hj:=by simp [atTotal,hj]
lemma atTotal_last {X:Type*} {n:ℕ} (h:Hist X n):atTotal h n=last n h:=by
  simp [atTotal,atIdx,last]

theorem actual_initial (v:ℝ) (root:Hist CostState 0) (n:ℕ) :
    ∀ᵐ h ∂pathKernel harmonicKernel n root,
      gapValue v (atIdx h 0 (Nat.zero_le _)) = gapValue v (last 0 root) ∧
      bit (atIdx h 0 (Nat.zero_le _)).1=bit (last 0 root).1 := by
  have hM (n:ℕ):MeasurableSet {h:Hist CostState n |
      gapValue v (atIdx h 0 (Nat.zero_le _)) = gapValue v (last 0 root) ∧
      bit (atIdx h 0 (Nat.zero_le _)).1=bit (last 0 root).1} := by
    exact (measurableSet_eq_fun ((gapValue_measurable v).comp (measurable_pi_apply _)) measurable_const).inter
      (measurableSet_eq_fun ((bit_meas.comp measurable_fst).comp (measurable_pi_apply _)) measurable_const)
  induction n with
  | zero =>
    simp only [pathKernel,Kernel.partialTraj_self,Kernel.id_apply]
    exact (ae_dirac_iff (hM 0)).mpr ⟨rfl,rfl⟩
  | succ n ih =>
    apply ae_pathKernel_succ harmonicKernel n root (hM (n+1))
    filter_upwards [ih] with h hh
    exact Filter.Eventually.of_forall (fun x=>by
      rw [atIdx_extend (Nat.zero_le n)]
      exact hh)

theorem actual_all_flip (root:Hist CostState 0) (n:ℕ) :
    ∀ᵐ h ∂pathKernel harmonicKernel n root,
      ∀i:Fin n,bit (atIdx h (i.val+1) i.isLt).1= !(bit (atIdx h i.val i.isLt.le).1) := by
  let R:Set (CostState×CostState):={p|bit p.2.1= !(bit p.1.1)}
  have hR:MeasurableSet R:=measurableSet_eq_fun
    ((bit_meas.comp measurable_fst).comp measurable_snd)
    (measurable_of_finite (f:=Bool.not) |>.comp ((bit_meas.comp measurable_fst).comp measurable_fst))
  exact all_actual_links harmonicKernel root hR step_flip n

/-- Every prefix at once satisfies its physical residual identity and exact
parity. This prevents substituting a terminal identity for a path identity. -/
theorem every_fields (v:ℝ) (root:Hist CostState 0) (n:ℕ) :
    ∀ᵐ h ∂pathKernel harmonicKernel n root,∀j ≤ n,
      gapValue v (atTotal h j)=gapValue v (last 0 root)-
        ∑i ∈ Finset.range j,currentExponent v (atTotal h (i+1)) ∧
      bit (atTotal h j).1=bitAt (bit (last 0 root).1) j := by
  filter_upwards [actual_initial v root n,all_mass_flow v root n,actual_all_flip root n] with h h0 hg hf
  intro j
  induction j with
  | zero=>
    intro _
    rw [atTotal_eq h (Nat.zero_le _),h0.1,h0.2,Finset.range_zero,Finset.sum_empty,sub_zero]
    exact ⟨rfl,rfl⟩
  | succ j ih=>
    intro hj
    obtain ⟨h1,h2⟩:=ih (Nat.le_of_succ_le hj)
    let i:Fin n:=⟨j,hj⟩
    have hstep:=hg i
    have hp:=hf i
    change gapValue v (atIdx h j (Nat.le_of_succ_le hj))=gapValue v (atIdx h (j+1) hj)+currentExponent v (atIdx h (j+1) hj) at hstep
    change bit (atIdx h (j+1) hj).1= !(bit (atIdx h j (Nat.le_of_succ_le hj)).1) at hp
    rw [atTotal_eq h (Nat.le_of_succ_le hj)] at h1 h2
    rw [atTotal_eq h hj,Finset.sum_range_succ,bitAt]
    refine ⟨?_,hp.trans (congrArg Bool.not h2)⟩
    have hx:currentExponent v (atTotal h (j+1))=currentExponent v (atIdx h (j+1) hj):=by rw [atTotal_eq h hj]
    linarith only [hstep,h1,hx]

end
end DotJac20261227.Eq1916AllFields




