import DotJac20261227.DayThinActualRetention230
import DotJac20261227.DayThinCutoffs170

open Real Finset Filter JacobsthalQueue.Cell JacobsthalQueue.FinalBridge226
open scoped BigOperators Topology
namespace DotJac20261227.DayThinTestingState231
open DotJac20261227.DayThinRates230 DotJac20261227.DayThinRetention230
open DotJac20261227.DayThinActualRetention230 DotJac20261227.MorningBetaMesh170
open DotJac20261227.DayActualMesh170 DotJac20261227.DayThinCutoffs170

noncomputable section
open Classical

def cutoffLow (w:ℝ) := Nat.primesLE ⌊w/(log w)^12⌋₊
def available (w δ:ℝ) (I:List ℕ):Finset ℕ := (testP w δ).filter (fun p=>∀q∈I,p < q)
def stateRef (w R:ℝ) : Finset ℕ→Finset ℕ→Bool→ℝ := fun s _ _=>R-∑p∈s,betaMinus w p

theorem testP_eq_outer (w δ:ℝ) : testP w δ=outer ⌊w/(log w)^12⌋₊ ⌊w^(w^δ)⌋₊ := by
  ext p
  unfold testP outer
  simp only [mem_filter]
  constructor
  · rintro ⟨hp,hlt⟩
    refine ⟨hp,lt_of_not_ge ?_⟩
    intro hle
    exact (not_le_of_gt hlt) ((Nat.le_floor_iff' (Nat.mem_primesLE.mp hp).2.ne_zero).mp hle)
  · rintro ⟨hp,hlt⟩
    refine ⟨hp,lt_of_not_ge ?_⟩
    intro hle
    exact (not_le_of_gt hlt) ((Nat.le_floor_iff' (Nat.mem_primesLE.mp hp).2.ne_zero).mpr hle)

theorem low_le_upper {w δ:ℝ} (hw:1 < w) (hv:1 ≤ log w) (hδ:0 ≤ δ) :
    ⌊w/(log w)^12⌋₊ ≤ ⌊w^(w^δ)⌋₊ := by
  apply Nat.floor_mono
  have hV:1 ≤ (log w)^12:=one_le_pow₀ hv
  have hW:0 ≤ w:=by linarith
  have hU:1 ≤ w^δ:=one_le_rpow hw.le hδ
  exact (div_le_self hW hV).trans (by
    exact (rpow_one w).symm.trans_le (rpow_le_rpow_of_exponent_le hw.le hU))

lemma available_append (w δ:ℝ) (I:List ℕ) (p:ℕ) :
    available w δ (I++[p])=prBelow (available w δ I) p := by
  ext q
  simp only [available,prBelow,mem_filter,List.mem_append,List.mem_singleton]
  constructor
  · rintro ⟨hq,hall⟩
    exact ⟨⟨hq,fun t ht=>hall t (Or.inl ht)⟩,hall p (Or.inr rfl)⟩
  · rintro ⟨⟨hq,hall⟩,hlt⟩
    refine ⟨hq,?_⟩
    intro t ht
    rcases ht with hi|he
    · exact hall t hi
    · subst t
      exact hlt

lemma available_last (w δ:ℝ) {I:List ℕ} {p:ℕ} (hp:∀q∈I,p < q) :
    available w δ (I++[p])=prBelow (testP w δ) p := by
  rw [available_append]
  ext q
  simp only [available,prBelow,mem_filter]
  constructor
  · rintro ⟨⟨hq,_⟩,hlt⟩
    exact ⟨hq,hlt⟩
  · rintro ⟨hq,hlt⟩
    exact ⟨⟨hq,fun t ht=>hlt.trans (hp t ht)⟩,hlt⟩

/-- Actual selected-set radius and true last endpoint of every discrete
test column, plus freshness of every remaining prime. -/
theorem actual_state_fields {w δ R lam:ℝ} {e₀:Bool}
    {I:List ℕ} {r b C:ℝ} {e:Bool} (path:ActualWalk w δ R lam e₀ I r b C e) :
    stateRef w R I.toFinset (available w δ I) e=r  ∧ 
    (I=[]  ∧  available w δ I=testP w δ  ∧  b=cutoffBeta w δ  ∨ 
      ∃p∈testP w δ,available w δ I=prBelow (testP w δ) p  ∧  b=betaMinus w p)  ∧ 
    I.toFinset ⊆ testP w δ  ∧  Disjoint I.toFinset (available w δ I) := by
  induction path with
  | root =>
    simp [stateRef,available]
  | @step I r b C e p path hn ht hp hord hkeep ih =>
    obtain ⟨hr,hend,hsub,hdis⟩:=ih
    have hpn:p∉I.toFinset:=fun hh=>lt_irrefl p (hord p (List.mem_toFinset.mp hh))
    have hset:(I++[p]).toFinset=insert p I.toFinset:=by ext q;simp
    refine ⟨?_,Or.inr ⟨p,hp,available_last w δ hord,rfl⟩,?_,?_⟩
    · rw [hset,stateRef,sum_insert hpn]
      unfold stateRef at hr
      linarith only [hr]
    · rw [hset]
      exact insert_subset hp hsub
    · apply disjoint_left.mpr
      intro q hq hq'
      exact lt_irrefl q ((mem_filter.mp hq').2 q (List.mem_toFinset.mp hq))

/-- The actual strict and closed beta coordinates at the current
testing row exactly equal the manuscript beta-minus and beta-plus. -/
theorem source_testing_coordinates {w δ R lam:ℝ} {e₀:Bool}
    {I:List ℕ} {r b C:ℝ} {e:Bool} (hw:1 < w) (hv:1 ≤ log w) (hδ:0 ≤ δ)
    (path:ActualWalk w δ R lam e₀ I r b C e) :
    beta E (log w) (cutoffLow w∪available w δ I)=b  ∧ 
    ∀p∈available w δ I,
      coord E (log w) (cutoffLow w) (available w δ I) p=betaMinus w p  ∧ 
      coord E (log w) (cutoffLow w) (available w δ I) (p+1)=betaPlus w p := by
  let u:=⌊w/(log w)^12⌋₊
  let z:=⌊w^(w^δ)⌋₊
  obtain ⟨_,hend,_,_⟩:=actual_state_fields path
  have ht:testP w δ=outer u z:=testP_eq_outer w δ
  have hcut: u ≤ z:=low_le_upper hw hv hδ
  have hlow:cutoffLow w=u.primesLE:=rfl
  rcases hend with ⟨_,hQ,hb⟩|⟨p,hp,hQ,hb⟩
  · rw [hlow,hQ,ht,hb]
    refine ⟨?_,?_⟩
    · rw [cover hcut]
      rfl
    · intro q hq
      obtain ⟨ha,hb'⟩:=actual_pair E (log w) hq
      rw [strict_V_is_primeBase] at ha
      rw [betaMinus_source,betaPlus_source]
      exact ⟨ha,hb'⟩
  · have hp':p∈outer u z:=ht ▸ hp
    rw [hlow,hQ,ht,hb]
    refine ⟨?_,?_⟩
    · rw [strict_cut hp',beta_true,strict_V_is_primeBase,betaMinus_source]
    · intro q hq
      obtain ⟨ha,hb'⟩:=actual_pair_desc E (log w) hq
      rw [strict_V_is_primeBase] at ha
      rw [betaMinus_source,betaPlus_source]
      exact ⟨ha,hb'⟩

#print axioms testP_eq_outer
#print axioms actual_state_fields
#print axioms source_testing_coordinates
end
end DotJac20261227.DayThinTestingState231
