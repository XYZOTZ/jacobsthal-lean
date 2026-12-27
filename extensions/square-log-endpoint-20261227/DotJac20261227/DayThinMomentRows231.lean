import DotJac20261227.DayThinNextExpectation231
import DotJac20261227.DayThinSchemeWeight231
import DotJac20261227.DayMoment231
import DotJac20261227.DayThinTestingDepth230

open Finset Real Filter JacobsthalQueue.Cell JacobsthalQueue.FinalBridge226
open scoped BigOperators Topology
namespace DotJac20261227.DayThinMomentRows231
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open BuchstabBridge LinearSieveFunctions NormalizedDeficits
open DotJac20261227.DayThinActualFamily231 DotJac20261227.DayThinLayer231
open DotJac20261227.DayThinObservables231 DotJac20261227.DayThinNextExpectation231
open DotJac20261227.DayThinTestingLeaves230 DotJac20261227.DayThinTestingState231
open DotJac20261227.DayThinActualRetention230 DotJac20261227.DayThinRates230
open DotJac20261227.DayThinCanonicalWalk230 DotJac20261227.DayThinTerminal231
open DotJac20261227.DayThinSchemeWeight231 DotJac20261227.DayThinTestingDepth230
open DotJac20261227.DayOuterModel170 DotJac20261227.DayOuter1893 DotJac20261227.DayActualMesh170
open DotJac20261227.Eq1946ActualSchemeTests DotJac20261227.Eq1946ActualSchemeEquiv
open DotJac20261227.Eq1916WordRows DotJac20261227.DayBernoulli231 DotJac20261227.DayMoment231
noncomputable section
open Classical

def refList (w δ R M:ℝ) (e₀:Bool) (I:List ℕ):ℝ :=
    ref M E (log w) (beta E (log w) (cutoffLow w)) (cutoffLow w) (stateRef w R)
      I.toFinset (available w δ I) (bitAt e₀ I.length)

def parents (w δ R lam:ℝ) (e₀:Bool) (L:LayerSample w) (n:ℕ) (t:ℕ):Finset (List ℕ) :=
    (GAt w δ R lam e₀ L n).filter (fun I=>t∈row w δ R lam e₀ I)

def Ycount (J:ℕ) (w δ R lam:ℝ) (e₀:Bool) (a:ℕ→ℤ) (L:LayerSample w) (n:ℕ) (t:ℕ):ℝ:=
    ∑I∈parents w δ R lam e₀ L n t,ΔWeight w I*sCount J w δ a (I++[t])

def Yref (w δ R lam M:ℝ) (e₀:Bool) (L:LayerSample w) (n:ℕ) (t:ℕ):ℝ:=
    ∑I∈parents w δ R lam e₀ L n t,ΔWeight w I*refList w δ R M e₀ (I++[t])

lemma row_available {w δ R lam:ℝ} {e₀:Bool} {I:List ℕ} :
    row w δ R lam e₀ I⊆available w δ I:=by
  intro p hp
  obtain ⟨hP,_,_,_,_,_,_,_,_,hord,_⟩:=mem_filter.mp hp
  exact mem_filter.mpr ⟨hP,hord⟩

lemma row_notmem {w δ R lam:ℝ} {e₀:Bool} {I:List ℕ} {p:ℕ} (hp:p∈row w δ R lam e₀ I):p∉I:=
  fun h=>lt_irrefl p ((mem_filter.mp (row_available hp)).2 p h)

lemma sCount_append (J:ℕ) (w δ:ℝ) (a:ℕ→ℤ) (I:List ℕ) (p:ℕ):
    sCount J w δ a (I++[p])=child J I.toFinset (cutoffLow w) (available w δ I) (shifted a) p := by
  have hset:(I++[p]).toFinset=insert p I.toFinset:=by ext q;simp
  unfold sCount child
  rw [←node_shift,hset,available_append]
  rfl

/-- True children are pairwise disjoint in each parent and bounded by
its real base count. Hence the sum of all Y_t is bounded by that actual
W count, not by a new count premise. -/
theorem count_mass_le_W (J:ℕ) (w δ R lam:ℝ) (e₀:Bool) (a:ℕ→ℤ) (L:LayerSample w) (n:ℕ)
    (hd:∀I∈GAt w δ R lam e₀ L n,0  ≤  ΔWeight w I):
    ∑p∈testP w δ,Ycount J w δ R lam e₀ a L n p  ≤  Wobs J w a (GAt w δ R lam e₀ L n) := by
  let G:=GAt w δ R lam e₀ L n
  unfold Ycount parents Wobs
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro I hI
  rw [←sum_filter]
  have hset:(testP w δ).filter (fun p=>p∈row w δ R lam e₀ I)=row w δ R lam e₀ I:=by
    ext p
    simp only [mem_filter]
    exact ⟨fun h=>h.2,fun h=>⟨(mem_filter.mp h).1,h⟩⟩
  rw [hset,←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hd I hI)
  simp_rw [sCount_append]
  have hh := real_recursion J I.toFinset (cutoffLow w) (available w δ I) (shifted a)
  have hnode:0  ≤  node J I.toFinset (cutoffLow w) (available w δ I) (shifted a):=by unfold node;positivity
  have hsub : (∑p∈row w δ R lam e₀ I,child J I.toFinset (cutoffLow w) (available w δ I) (shifted a) p) ≤
      ∑p∈available w δ I,child J I.toFinset (cutoffLow w) (available w δ I) (shifted a) p :=
    sum_le_sum_of_subset_of_nonneg row_available (fun p _ _=>by unfold child node;positivity)
  unfold mCount
  rw [←base_shift]
  linarith only [hsub,hh,hnode]

lemma count_le_unpresieved (J:ℕ) (w δ:ℝ) (a:ℕ→ℤ) (I:List ℕ) (p:ℕ):
    sCount J w δ a (I++[p])  ≤  (zeroBase J (insert p I.toFinset) ∅ (override a p (a p))).card := by
  have hset:(I++[p]).toFinset=insert p I.toFinset:=by ext q;simp
  have hov:override a p (a p)=a:=by funext t;unfold override;split <;> simp_all
  unfold sCount zeroNode
  rw [hset,hov]
  apply Nat.cast_le.mpr
  exact card_le_card (fun j hj=>by
    have hb:= (mem_filter.mp hj).1
    have hb':=mem_filter.mp hb
    exact mem_filter.mpr ⟨hb'.1,hb'.2.1,fun t ht=>False.elim (notMem_empty t ht)⟩)

/-- Literal H row test (1934) indeed dominates Δ_tY_t. The tested count
uses neither the small-prime survivors nor the later avoidance, just as
in the original manuscript. -/
theorem count_row_le_H (J:ℕ) (w δ R lam:ℝ) (e₀:Bool) (a:ℕ→ℤ) (L:LayerSample w) (n:ℕ) (t:ℕ)
    (hΔ:0  ≤  Δ w t) (hd:∀I∈GAt w δ R lam e₀ L n,0  ≤  ΔWeight w I):
    Δ w t*Ycount J w δ R lam e₀ a L n t  ≤  Hobs J w a (parents w δ R lam e₀ L n t) t (a t) := by
  unfold Hobs Ycount
  apply mul_le_mul_of_nonneg_left _ hΔ
  apply sum_le_sum
  intro I hI
  exact mul_le_mul_of_nonneg_left (count_le_unpresieved J w δ a I t) (hd I (mem_filter.mp hI).1)

/-- Real comparison child sums use the same retained predecessors.
The exact child mass is divided by t, and its bound comes from the
actual retained endpoint, not from any symbolic reference input. -/
theorem actual_reference_rows {δ:ℝ} (hδ:0 < δ) (hδ':δ < 1):
    ∀ᶠ w:ℝ in atTop,∀ (R lam M:ℝ) (e₀:Bool) (L:LayerSample w) (n:ℕ),
      0  ≤  M → (if e₀ then 2*cutoffBeta w δ  ≤  R else cutoffBeta w δ  ≤  R) →
      ∀t∈testP w δ,
      0  ≤  Yref w δ R lam M e₀ L n t ∧
        Yref w δ R lam M e₀ L n t  ≤  sieveA*M*sPrime w (GAt w δ R lam e₀ L n)/(t:ℝ) := by
  filter_upwards [actual_reference_bound hδ hδ',actual_sampling_rates hδ hδ'] with w href hrate
  intro R lam M e₀ L n hM hroot t ht
  let G:=GAt w δ R lam e₀ L n
  have ht0:0 < (t:ℝ):=by exact_mod_cast (hrate t ht).1.pos
  have hd:∀I∈G,0  ≤  ΔWeight w I:=by
    intro I hI
    obtain ⟨_,⟨r,b,C,e,hp⟩,_⟩:=mem_GAt.mp hI
    exact prod_nonneg (fun p hp'=> (zero_lt_one.trans (hrate p (walk_mem_test hp p (List.mem_toFinset.mp hp'))).2.2.2.2.2.1).le)
  have hpoint:∀I∈parents w δ R lam e₀ L n t,0  ≤  refList w δ R M e₀ (I++[t]) ∧
      refList w δ R M e₀ (I++[t])  ≤  sieveA*(mass M I.toFinset/(t:ℝ)):=by
    intro I hI
    have hcan:canExtend w δ R lam e₀ t I:=(mem_filter.mp (mem_filter.mp hI).2).2
    obtain ⟨r,b,C,e,hp⟩:=(extend_iff_child w δ R lam e₀ t I).mp hcan
    have hpath:=actual_walk_iff.mpr hp
    have hbound:=href M R lam e₀ (I++[t]) r b C e hM hpath hroot
    have he: e=bitAt e₀ (I++[t]).length:=(DayThinBetaWalkFields230.walk_index_fields hpath).2.2.2.2.2
    dsimp only at hbound
    unfold refList
    rw [←he]
    have hset:(I++[t]).toFinset=insert t I.toFinset:=by ext p;simp
    rw [hset,mass_insert M (by simpa only [List.mem_toFinset] using row_notmem (mem_filter.mp hI).2)] at hbound
    rw [hset]
    exact hbound
  refine ⟨sum_nonneg (fun I hI=>mul_nonneg (hd I (mem_filter.mp hI).1) (hpoint I hI).1),?_⟩
  unfold Yref
  calc
    _  ≤  ∑I∈parents w δ R lam e₀ L n t,ΔWeight w I*(sieveA*(mass M I.toFinset/(t:ℝ))):=
      sum_le_sum (fun I hI=>mul_le_mul_of_nonneg_left (hpoint I hI).2 (hd I (mem_filter.mp hI).1))
    _  ≤  ∑I∈G,ΔWeight w I*(sieveA*(mass M I.toFinset/(t:ℝ))):=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun I hI _=>mul_nonneg (hd I hI)
        (mul_nonneg sieveA_pos.le (div_nonneg (by unfold mass;positivity) ht0.le)))
    _=sieveA*M*sPrime w G/(t:ℝ):=by
      unfold sPrime;rw [mul_sum,sum_div]
      apply sum_congr rfl
      intro I hI
      obtain ⟨_,⟨r,b,C,e,hp⟩,_⟩:=mem_GAt.mp hI
      rw [mass_from_pathWeight (actual_walk_iff.mpr hp)]
      ring

#print axioms row_available
#print axioms sCount_append
#print axioms count_mass_le_W
#print axioms count_le_unpresieved
#print axioms count_row_le_H
#print axioms actual_reference_rows
end
end DotJac20261227.DayThinMomentRows231
