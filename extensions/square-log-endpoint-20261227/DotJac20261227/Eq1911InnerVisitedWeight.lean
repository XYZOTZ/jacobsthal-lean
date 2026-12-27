import DotJac20261227.Eq1911InnerTrace
import DotJac20261227.DayInnerRelative170

namespace DotJac20261227.Eq1911InnerVisitedWeight
open Filter Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators Topology
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open FinitePathMeasures FinitePathGeometry TransitionKernels ArrivalKernelGeometry
open Eq1916WordRows Eq1911InnerLabelGrid Eq1911InnerTrace
open DotJac20261227.DayInnerGrid170 DotJac20261227.DayPathFamilies170 DotJac20261227.DayFirstStop170
open DotJac20261227.DayScheduledOuter170 DotJac20261227.DayInnerRelative170 DotJac20261227.DayProductTraceMass170
open DotJac20261227.DayCutoffs170 DotJac20261227.DayLossPartition170
noncomputable section
open Classical

/-- The actual root radius and previous cutoff define the true harmonic state
in either starting parity, with relaxed physical ratios of §172.3. -/
theorem physical_inner_root {r D:ℝ} (hr:0<r) (hD:0<D) (e:Bool)
    (hs:if e then (199/100:ℝ)≤r/D else (99/100:ℝ)≤r/D) :
    ∃ s:OAI.Erdos970.NumberTheoryLean.FinitePathMeasures.State, bit s=e ∧ currentExponent (Real.log r) (s,0)=D ∧
      ((199/100:ℝ)≤ stateRatio s ∨ bit s=false) :=by
  have hh:0<r/D:=div_pos hr hD
  cases e with
  | false=>
    simp only [Bool.false_eq_true,ite_false] at hs
    let x:OddState:=⟨r/D,by linarith⟩
    let s:OAI.Erdos970.NumberTheoryLean.FinitePathMeasures.State:=.inr x
    refine ⟨s,rfl,?_,Or.inr rfl⟩
    change Real.exp (Real.log r-0)/(r/D)=D
    rw [sub_zero,Real.exp_log hr]
    field_simp
  | true=>
    simp only [ite_true] at hs
    let x:EvenState:=⟨r/D,by linarith⟩
    let s:OAI.Erdos970.NumberTheoryLean.FinitePathMeasures.State:=.inl x
    refine ⟨s,rfl,?_,Or.inl hs⟩
    change Real.exp (Real.log r-0)/(r/D)=D
    rw [sub_zero,Real.exp_log hr]
    field_simp

/-- The short-and-distinct portion of the actual visited second tree has the
(1912) mass bound; the outer selected primes are NOT divided out a second
 time. Long and repeated-cell families are controlled separately. -/
theorem actual_inner_visit_weight {δ:ℝ} (hδ:0<δ) (hδ1:δ<1) :
    ∀ᶠ w:ℝ in atTop,∀ (R:ℝ) (e₀:Bool) (s₀:Finset ℕ) (fuel:ℕ)
      (H:Finset DotJac20261227.DayPathFamilies170.State),
      let v:=Real.log w
      let r:=R+w^(-8:ℝ)
      let D:=w^δ
      let Γ:=1/w^10
      let l:=innerTag w δ
      let R₀:=R+∑p∈s₀,(l p-Γ)
      let all:=outer ⌊lower w⌋₊ ⌊upper w δ⌋₊
      let rows:=keep R₀ Γ l
      let stop:Stop:=fun _ _=>false
      R>v^6 → 9/10*D≤r → (if e₀ then (199/100:ℝ)≤r/D else (99/100:ℝ)≤r/D) →
      Disjoint s₀ all → H⊆visit stop rows false fuel s₀ all e₀ →
      (∀a∈H,(a.1\s₀).card≤⌈100*v⌉₊ ∧ Set.InjOn (innerIdx w δ) ↑(a.1\s₀) ∧
        param R₀ Γ l a.1 a.2.1 a.2.2≤v^6) →
      (∑ a∈H,weight (a.1\s₀))≤(4000*Real.exp 1)*v^15/D^2:=by
  filter_upwards [actual_inner_1912 hδ hδ1,inner_grid_good hδ,eventually_gt_atTop (1:ℝ)] with w ht hg hw
  intro R e₀ s₀ fuel H
  dsimp only
  let v:=Real.log w
  let r:=R+w^(-8:ℝ)
  let D:=w^δ
  let Γ:=1/w^10
  let l:=innerTag w δ
  let R₀:=R+∑p∈s₀,(l p-Γ)
  let all:=outer ⌊lower w⌋₊ ⌊upper w δ⌋₊
  let rows:=keep R₀ Γ l
  let stop:Stop:=fun _ _=>false
  intro hR hDr hratio hdis hH hfields
  have hD:0<D:=Real.rpow_pos_of_pos (zero_lt_one.trans hw) _
  have hr:0<r:=lt_of_lt_of_le (by positivity) hDr
  obtain ⟨s,he,hprev,hs⟩:=physical_inner_root hr hD e₀ hratio
  have hmass:=ht R s hR hDr hprev.ge hs
  have hrows:∀ s Q,rows s Q⊆Q:=fun _ _=>filter_subset ..
  have hpr:∀p∈all,p.Prime:=fun p hp=>(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  let cap:=⌈100*v⌉₊
  let F:=fun n=>innerProducts w δ R (v^6) e₀ n
  have hmem:∀a∈H,(a.1\s₀).card≤cap ∧ primeProduct (a.1\s₀)∈F (a.1\s₀).card:=by
    intro a ha
    obtain ⟨hn,hdist,hend⟩:=hfields a ha
    have hm:=actual_trace_product hw hg s₀ e₀ fuel a hdis (hH ha) hdist hend
    exact ⟨hn,hm.2⟩
  apply (relative_weight_le_product_envelope stop rows hrows s₀ all fuel cap e₀ false hpr hdis H hH F hmem).trans
  rw [he] at hmass
  exact hmass

end
end DotJac20261227.Eq1911InnerVisitedWeight
