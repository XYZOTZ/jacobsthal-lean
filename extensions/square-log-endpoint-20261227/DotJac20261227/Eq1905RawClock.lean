import DotJac20261227.Eq1905Growing
/-! Raw clocks are the sums of the manuscript's actual logarithmic costs. -/
namespace DotJac20261227.Eq1905RawClock
open Filter Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal
open OAI.Erdos970 NumberTheoryLean.FinitePathMeasures NumberTheoryLean.FinitePathGeometry
open NumberTheoryLean.LowStateHorizon Erdos970Dependency.MarkedVisits
noncomputable section

def stepExact {N : ℕ} (k : ℕ) (hk : k<N) (y : RawHistory N) : Prop :=
  let old := y ⟨k,Finset.mem_Iic.mpr hk.le⟩
  let next := y ⟨k+1,Finset.mem_Iic.mpr hk⟩
  next.2=old.2+cost (stateRatio next.1)

lemma stepExact_measurable {N : ℕ} (k : ℕ) (hk : k<N) :
    MeasurableSet {y : RawHistory N | stepExact k hk y} := by
  unfold stepExact
  exact measurableSet_eq_fun
    (measurable_snd.comp (measurable_pi_apply (⟨k+1,Finset.mem_Iic.mpr hk⟩ : Finset.Iic N)))
    ((measurable_snd.comp (measurable_pi_apply (⟨k,Finset.mem_Iic.mpr hk.le⟩ : Finset.Iic N))).add
      (cost_measurable.comp (stateRatio_measurable.comp (measurable_fst.comp
       (measurable_pi_apply (⟨k+1,Finset.mem_Iic.mpr hk⟩ : Finset.Iic N))))))

lemma one_step (k : ℕ) (past : RawHistory k) :
    ∀ᵐ y ∂rawExtension k (k+1) past,stepExact k (Nat.lt_succ_self k) y := by
  let E : Set CostState := {z | z.2=(rawLast k past).2+cost (stateRatio z.1)}
  have hm : MeasurableSet E := measurableSet_eq_fun measurable_snd
    (measurable_const.add (cost_measurable.comp (stateRatio_measurable.comp measurable_fst)))
  have hs : ∀ᵐ y ∂rawExtension k (k+1) past, rawLast (k+1) y ∈ E := by
    apply (ae_map_iff (rawLast_measurable _).aemeasurable hm).mp
    rw [rawExtension_last_step]
    exact costKernel_time_update _
  filter_upwards [hs,rawExtension_retains_prefix (Nat.le_succ k) past] with y hy hp
  have he := congrFun hp (⟨k,by simp⟩ : Finset.Iic k)
  change y ⟨k,_⟩=rawLast k past at he
  unfold stepExact
  rw [he]
  exact hy

theorem actual_coordinate {a N k : ℕ} (hak : a≤k) (hk : k<N) (past : RawHistory a) :
    ∀ᵐ y ∂rawExtension a N past,stepExact k hk y := by
  have he : (rawExtension a N past).map (rawPrefix hk)=rawExtension a (k+1) past :=
    Kernel.partialTraj_map_frestrictLe₂_apply (X:=fun _ => CostState) (κ:=historyKernel) past hk
  have ht : ∀ᵐ y ∂rawExtension a (k+1) past,stepExact k (Nat.lt_succ_self k) y := by
    have hc : rawExtension a (k+1)=rawExtension k (k+1) ∘ₖ rawExtension a k :=
      (Kernel.partialTraj_comp_partialTraj hak (Nat.le_succ k)).symm
    rw [hc]
    exact Kernel.ae_comp_of_ae_ae (stepExact_measurable k _) (Eventually.of_forall (one_step k))
  rw [←he] at ht
  exact (ae_map_iff (rawPrefix_measurable hk).aemeasurable (stepExact_measurable k _)).mp ht

def atStep {N : ℕ} (y : RawHistory N) (i : ℕ) : CostState :=
  y ⟨min i N,Finset.mem_Iic.mpr (min_le_right ..)⟩

theorem actual_window_cost {N : ℕ} (a n : ℕ) (h : a+n≤N) (past : RawHistory 0) :
    ∀ᵐ y ∂rawExtension 0 N past,(atStep y (a+n)).2=(atStep y a).2+
      ∑ i∈Finset.range n,cost (stateRatio (atStep y (a+i+1)).1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hk : a+n<N := by omega
    filter_upwards [ih (by omega),actual_coordinate (Nat.zero_le _) hk past] with y hy hstep
    have e : (atStep y (a+n+1)).2=(atStep y (a+n)).2+cost (stateRatio (atStep y (a+n+1)).1) := by
      simpa only [stepExact,atStep,min_eq_left (by omega : a+n+1≤N),min_eq_left hk.le] using hstep
    rw [Finset.sum_range_succ,show a+(n+1)=a+n+1 by omega,e,hy]
    ring
end
end DotJac20261227.Eq1905RawClock
