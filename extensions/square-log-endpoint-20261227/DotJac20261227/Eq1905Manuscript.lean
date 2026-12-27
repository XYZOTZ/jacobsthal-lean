import DotJac20261227.Eq1905Speed
import DotJac20261227.Eq1905RawClock

/-! Literal manuscript window sum, with the a-th step excluded, the b-th
included, and N=ceil(100v). -/
namespace DotJac20261227.Eq1905Manuscript
open Filter Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal Topology
open OAI.Erdos970 NumberTheoryLean.FinitePathMeasures Erdos970Dependency.MarkedVisits NumberTheoryLean.FinitePathGeometry
open Eq1905GrowingRaw Eq1905RawClock Eq1905Speed Eq1905CycleTilt
noncomputable section

def badCostWindow {N : ℕ} (a b : Finset.Iic N) (μ δ : ℝ) : Set (RawHistory N) :=
  {y | a.1≤b.1 ∧ μ*((b.1-a.1:ℕ):ℝ)+δ <
    ∑ j∈Finset.range (b.1-a.1),cost (stateRatio (atStep y (a.1+j+1)).1)}

theorem window_ae_iff {N : ℕ} (a b : Finset.Iic N) (past : RawHistory 0) (μ δ : ℝ) :
    ∀ᵐ y ∂rawExtension 0 N past,(y∈badWindow a b μ δ ↔ y∈badCostWindow a b μ δ) := by
  by_cases hab : a.1≤b.1
  · have hab' : a.1+(b.1-a.1)=b.1 := by omega
    have hbN : b.1≤N := Finset.mem_Iic.mp b.2
    have hs := actual_window_cost (N:=N) a.1 (b.1-a.1) (by omega) past
    filter_upwards [hs] with y hy
    rw [hab'] at hy
    have ha' : atStep y a.1=y a := by simp [atStep,min_eq_left (Finset.mem_Iic.mp a.2)]
    have hb' : atStep y b.1=y b := by simp [atStep,min_eq_left (Finset.mem_Iic.mp b.2)]
    rw [ha',hb'] at hy
    simp only [badWindow,badCostWindow,Set.mem_ofPred_eq,hab,true_and]
    constructor <;> intro h <;> linarith
  · exact Eventually.of_forall (fun y => by simp [badWindow,badCostWindow,hab])

theorem all_window_cost_mass {N : ℕ} (μ δ : ℝ) (past : RawHistory 0) :
    rawExtension 0 N past (⋃ a : Finset.Iic N, ⋃ b : Finset.Iic N, badCostWindow a b μ δ)
      = bad (N:=N) past μ δ := by
  have hs : ∀ᵐ y ∂rawExtension 0 N past, ∀ a b : Finset.Iic N,
       (y∈badWindow a b μ δ ↔ y∈badCostWindow a b μ δ) := by
    simp only [ae_all_iff]
    exact fun a b => window_ae_iff a b past μ δ
  apply measure_congr
  filter_upwards [hs] with y hy
  apply propext
  simp only [Set.mem_iUnion]
  exact exists_congr (fun a => exists_congr (fun b => (hy a b).symm))

theorem equation1905_invariant_drift (ε : ℝ) (he : 0<ε) :
    ∃ c C : ℝ, 0<c ∧ 0≤C ∧ ∀ᶠ v : ℝ in atTop, ∀ past : RawHistory 0,
      let N := ⌈100*v⌉₊
      (rawExtension 0 N past (⋃ a : Finset.Iic N, ⋃ b : Finset.Iic N,
        badCostWindow a b drift (ε*v))).toReal ≤ C*Real.exp (-c*v) := by
  obtain ⟨c,C,hc,hC,ht⟩ := true_exponential ε he
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [ht,eventually_ge_atTop (0:ℝ)] with v hv hv0
  intro past
  dsimp only
  rw [all_window_cost_mass]
  exact hv _ (Nat.ceil_lt_add_one (by positivity : (0:ℝ)≤100*v)).le past

end
end DotJac20261227.Eq1905Manuscript
