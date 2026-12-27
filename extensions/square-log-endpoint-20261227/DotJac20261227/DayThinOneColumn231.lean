import DotJac20261227.DayThinTestingState231
import DotJac20261227.DayThinBetaIntervals230
import DotJac20261227.DayTestingRecurrenceCore231

open Real Filter Finset JacobsthalQueue.Cell JacobsthalQueue.FinalBridge226
open scoped Topology BigOperators
namespace DotJac20261227.DayThinOneColumn231
open DotJac20261227.DayThinRates230 DotJac20261227.DayThinActualRetention230 DotJac20261227.DayThinBetaIntervals230
open DotJac20261227.DayThinRetention230 DotJac20261227.DayThinTestingState231
open DotJac20261227.DayThinCutoffs170 DotJac20261227.DayActualMesh170
open DotJac20261227.DayOuterModel170 DotJac20261227.DayOuter1893
open DotJac20261227.DayTestingRecurrenceCore231 DotJac20261227.MorningBetaMesh170
noncomputable section
open Classical

def keepTest (w:ℝ) (Q:Finset ℕ) (r:ℝ) (e:Bool) : Finset ℕ :=
  Q.filter (fun p=>e=true ∨ 3*betaMinus w p < r)

lemma beta_mono_actual {v:ℝ} {S T:Finset ℕ} (hv:0 < v) (hST:S ⊆ T) (hp:∀p∈T,p.Prime) :
    beta E v S ≤ beta E v T := by
  unfold beta
  apply one_div_le_one_div_of_le (mul_pos (mul_pos E_pos hv) (product_pos hp))
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg E_pos.le hv.le)
  unfold productV
  apply DotJac20261227.OddPrimeProduct177.subset_product_lower S T hST
  intro p hp'
  have hh:=DotJac20261227.OddPrimeProduct177.base_bounds (hp p hp').two_le
  have hh' : 0 ≤ DotJac20261227.OddPrimeProduct177.base p ∧ DotJac20261227.OddPrimeProduct177.base p ≤ 1 := ⟨hh.1.le,hh.2⟩
  simpa only [DotJac20261227.OddPrimeProduct177.base,one_div] using hh'

/-- The actual single retained testing column satisfies the unclipped
local recurrence used in (1936). Its true endpoint, child beta,
radius decrement and upper-row omissions are derived from Walk. -/
theorem actual_one_column {δ:ℝ} (hδ:0 < δ) (hδ1:δ < 1) :
    ∀ᶠ w:ℝ in atTop,∀ (J:ℕ) (a:ℕ→ℤ) (M R lam:ℝ) (e₀:Bool)
      (I:List ℕ) (r b C:ℝ) (e:Bool),
      0 ≤ M→ActualWalk w δ R lam e₀ I r b C e→
      (if e₀ then 2*cutoffBeta w δ ≤ R else cutoffBeta w δ ≤ R)→
      let S:=I.toFinset
      let Q:=available w δ I
      let low:=cutoffLow w
      let κ:=beta E (log w) low
      let Rf:=stateRef w R
      signed e (base J S low a-mass M S)+
        (∑p∈keepTest w Q r e,discrepancy J low a M E (log w) κ Rf
          (insert p S) (prBelow Q p) (!e)) ≤ 
        discrepancy J low a M E (log w) κ Rf S Q e := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1,actual_sampling_rates hδ hδ1] with w hw hv1 hrate
  intro J a M R lam e₀ I r b C e hM path hroot
  let v:=log w
  let S:=I.toFinset
  let Q:=available w δ I
  let low:=cutoffLow w
  let κ:=beta E v low
  let Rf:=stateRef w R
  have hv:=log_pos hw
  obtain ⟨hr,_,hSP,hSQ⟩:=actual_state_fields path
  change Rf S Q e=r at hr
  have hQp:Q ⊆ testP w δ:=filter_subset _ _
  have hlow:low=Nat.primesLE ⌊w/(log w)^12⌋₊:=rfl
  have hTest: testP w δ=outer ⌊w/(log w)^12⌋₊ ⌊w^(w^δ)⌋₊:=testP_eq_outer w δ
  have hLQ:Disjoint low Q:=by
    apply (separate ⌊w/(log w)^12⌋₊ ⌊w^(w^δ)⌋₊).mono (by rw [hlow]) _
    rwa [←hTest]
  have hp:∀p∈low∪Q,p.Prime:=by
    intro p h
    rcases mem_union.mp h with hl|hq
    · exact (Nat.mem_primesLE.mp hl).2
    · exact (hrate _ (hQp hq)).1
  have hκ:0 < κ:=one_div_pos.mpr (mul_pos (mul_pos E_pos hv)
    (product_pos (fun p hp'=>hp p (mem_union_left _ hp'))))
  have hb0:0 < beta E v (low∪Q):=one_div_pos.mpr (mul_pos (mul_pos E_pos hv) (product_pos hp))
  obtain ⟨hbEq,hcoords⟩ := source_testing_coordinates hw hv1 hδ.le path
  change beta E v (low∪Q)=b at hbEq
  have hb:0 < b:=hbEq ▸ hb0
  have hκb:κ ≤ b:=by rw [←hbEq];exact beta_mono_actual hv (subset_union_left ..) hp
  have hc:∀p∈testP w δ,0 ≤ rate w p:=fun p hp=>(show 0 ≤ (1-δ)/2 by linarith).trans
    (hrate p hp).2.2.2.1
  have hadm := (walk_fields (betaMinus_monotone hv) (fun p hp=>root_beta_cap hv hp) hc hroot path).2.2.2.2.2.2
  have hr0:0 < r:=by cases e  <;> simp_all  <;> linarith only [hadm,hb]
  have hm:0 ≤ mass M S:=by unfold mass;positivity
  have hChild (p:ℕ) (hp:p∈Q):
      Rf (insert p S) (prBelow Q p) (!e)=r-betaMinus w p:=by
    have hf:p∉S:=fun h=>disjoint_left.mp hSQ h hp
    change R-∑t∈insert p S,betaMinus w t=_
    change R-∑t∈S,betaMinus w t=r at hr
    rw [sum_insert hf]
    linarith only [hr]
  have hplus (p:ℕ) (hp':p∈Q):betaPlus w p ≤ b:=by
    rw [←(hcoords p hp').2,←hbEq]
    unfold coord
    apply beta_mono_actual hv _ hp
    intro t ht
    rcases mem_union.mp ht with h|h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_filter.mp h).1
  have hbdom:if e then 1 < Rf S Q e/κ else 1 ≤ Rf S Q e/κ:=by
    change stateRef w R I.toFinset (available w δ I) e=r at hr
    cases e with
    | false =>
      change Rf S Q false=r at hr
      rw [ite_eq_right (by decide),hr]
      exact (one_le_div hκ).mpr (by simpa using hκb.trans (show b ≤ r from hadm))
    | true =>
      change Rf S Q true=r at hr
      rw [ite_eq_left (by decide),hr]
      exact (lt_div_iff₀ hκ).mpr (by change 1*κ < r;have hh:2*b ≤ r:=hadm;linarith)
  dsimp only
  cases e with
  | true =>
    have hCh (p:ℕ) (hp:p∈Q):Rf (insert p S) (prBelow Q p) false=r-betaMinus w p:=hChild p hp
    have hT:keepTest w Q r true=Q:=by simp [keepTest]
    have hgeom:∀p∈Q,coord E v low Q (p+1) < Rf S Q true  ∧ 
        Rf S Q true-coord E v low Q p ≤ Rf (insert p S) (prBelow Q p) false:=by
      intro p hp'
      rw [(hcoords p hp').1,(hcoords p hp').2,hr,hCh p hp']
      exact ⟨by have hh:2*b ≤ r:=hadm;linarith only [hplus p hp',hb,hh],le_rfl⟩
    have href:=even_model Rf hm E_pos hv hκ.le hLQ hp hSQ hgeom
    have hbase:=base_reference_even Rf hm hκ (show 1 < Rf S Q true/κ from hbdom)
    change base J S low a-mass M S+
      ∑p∈keepTest w Q r true,discrepancy J low a M E v κ Rf (insert p S) (prBelow Q p) false ≤ 
      discrepancy J low a M E v κ Rf S Q true
    rw [hT]
    exact even_unclipped J low Q S a M E v κ Rf href hbase
  | false =>
    have hCh (p:ℕ) (hp:p∈Q):Rf (insert p S) (prBelow Q p) true=r-betaMinus w p:=hChild p hp
    let T:=keepTest w Q r false
    have hT:T ⊆ Q:=filter_subset ..
    have hgeom:∀p∈Q,(p∈T→Rf S Q false-coord E v low Q p ≤ Rf (insert p S) (prBelow Q p) true)
         ∧ (p∉T→Rf S Q false ≤ 3*coord E v low Q p):=by
      intro p hp'
      rw [(hcoords p hp').1,hr,hCh p hp']
      refine ⟨fun _=>le_rfl,?_⟩
      intro hnot
      by_contra! hhi
      exact hnot (mem_filter.mpr ⟨hp',Or.inr hhi⟩)
    have hdom:∀p∈T,2 ≤ Rf (insert p S) (prBelow Q p) true/coord E v low Q p:=by
      intro p hp'
      have hq:=hT hp'
      have hhi:3*betaMinus w p < r:=((mem_filter.mp hp').2).resolve_left (by decide)
      rw [(hcoords p hq).1,hCh p hq]
      exact (le_div_iff₀ (beta_minus_pos hv p)).mpr (by linarith)
    have href:=odd_model Rf hm E_pos hv hκ.le (by rw [hr];exact hr0) hLQ hp hT hSQ hgeom hdom
    have hbase:=base_reference_odd Rf hm hκ (show 1 ≤ Rf S Q false/κ from hbdom)
    simp only [signed,Bool.false_eq_true,ite_false,neg_sub,Bool.not_false]
    change mass M S-base J S low a+
      ∑p∈T,discrepancy J low a M E v κ Rf (insert p S) (prBelow Q p) true ≤ 
      discrepancy J low a M E v κ Rf S Q false
    exact odd_unclipped J low Q T S a M E v κ Rf hT href hbase

#print axioms beta_mono_actual
#print axioms actual_one_column
end
end DotJac20261227.DayThinOneColumn231
