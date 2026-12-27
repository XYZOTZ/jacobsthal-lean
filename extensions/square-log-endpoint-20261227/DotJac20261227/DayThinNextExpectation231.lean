import DotJac20261227.DayThinLayer231
import DotJac20261227.DayBernoulliPartition231

open Finset Real
open scoped BigOperators
namespace DotJac20261227.DayThinNextExpectation231
open DotJac20261227.DayThinActualFamily231 DotJac20261227.DayThinLayer231
open DotJac20261227.DayThinObservables231 DotJac20261227.DayThinTestingLeaves230
open DotJac20261227.DayThinBetaWalkFields230 DotJac20261227.DayThinCanonicalWalk230
open DotJac20261227.DayThinActualRetention230 DotJac20261227.DayThinRates230 DotJac20261227.DayThinRetention230
open DotJac20261227.Eq1946ActualSchemeTests (canExtend)
noncomputable section
open Classical

def replaceLayer {w:ℝ} (L:LayerSample w) (i:Fin (DotJac20261227.Eq1946ActualSchemeFinite.height w)) (S:Finset ℕ):LayerSample w:=
  fun j=>if j=i then S else L j

lemma picked_congr_below {w:ℝ} {L L':LayerSample w} {I:List ℕ}
    (h:∀ i:Fin (DotJac20261227.Eq1946ActualSchemeFinite.height w),i.val < I.length → L i=L' i):
    picked w L I ↔ picked w L' I:=by
  unfold picked
  constructor <;> intro hI i hi
  · rw [←h i hi];exact hI i hi
  · rw [h i hi];exact hI i hi

lemma GAt_congr_below {w δ R lam:ℝ} {e₀:Bool} {L L':LayerSample w} {n:ℕ}
    (h:∀i:Fin (DotJac20261227.Eq1946ActualSchemeFinite.height w),i.val < n → L i=L' i):
    GAt w δ R lam e₀ L n=GAt w δ R lam e₀ L' n:=by
  ext I
  simp only [mem_GAt]
  by_cases hI:I.length=n
  · simp only [hI,true_and]
    rw [picked_congr_below (fun i hi=>h i (hI ▸ hi))]
  · simp [hI]

lemma LAt_congr_below {w δ R lam:ℝ} {e₀:Bool} {L L':LayerSample w} {n:ℕ}
    (h:∀i:Fin (DotJac20261227.Eq1946ActualSchemeFinite.height w),i.val < n → L i=L' i):
    LAt w δ R lam e₀ L n=LAt w δ R lam e₀ L' n:=by
  ext I
  simp only [mem_LAt]
  by_cases hI:I.length=n
  · simp only [hI,true_and]
    rw [picked_congr_below (fun i hi=>h i (hI ▸ hi))]
  · simp [hI]

lemma GAt_replace_same {w δ R lam:ℝ} (e₀:Bool) (L:LayerSample w) {n:ℕ} (hn:n < DotJac20261227.Eq1946ActualSchemeFinite.height w) (S:Finset ℕ):
    GAt w δ R lam e₀ (replaceLayer L ⟨n,hn⟩ S) n=GAt w δ R lam e₀ L n :=by
  apply GAt_congr_below
  intro i hi
  have hne:i≠⟨n,hn⟩:=fun h=>by subst i;exact lt_irrefl _ hi
  unfold replaceLayer
  rw [ite_eq_right hne]

/-- Exact next-layer score equality at a fixed already-sampled prefix.
The append image uses every actual child precisely once; the actual
Bernoulli factor for the newly sampled coordinate is Δ_t. -/
theorem next_Zlayer {w δ R lam M:ℝ} (J:ℕ) (e₀:Bool) (a:ℕ→ℤ) (L:LayerSample w) {n:ℕ}
    (hn:n < DotJac20261227.Eq1946ActualSchemeFinite.height w) (S:Finset ℕ):
    Zlayer J w δ R lam M e₀ a (replaceLayer L ⟨n,hn⟩ S) (n+1)=
      ∑I∈GAt w δ R lam e₀ L n\LAt w δ R lam e₀ L n,
        ∑p∈(row w δ R lam e₀ I).filter (fun p=>p∈S),ΔWeight w I*Δ w p*zList J w δ R M e₀ a (I++[p]) := by
  unfold Zlayer
  rw [children_exact e₀ (replaceLayer L ⟨n,hn⟩ S) hn,
      GAt_replace_same e₀ L hn S]
  have hreplace:replaceLayer L ⟨n,hn⟩ S ⟨n,hn⟩=S:=by unfold replaceLayer;rw [ite_eq_left rfl]
  rw [hreplace,
      sum_image append_pair_injective.injOn,sum_filter,sum_product]
  let G:=GAt w δ R lam e₀ L n
  let T:=LAt w δ R lam e₀ L n
  let f:=fun I:List ℕ=>∑p∈(row w δ R lam e₀ I).filter (fun p=>p∈S),
      ΔWeight w I*Δ w p*zList J w δ R M e₀ a (I++[p])
  have ht:T⊆G:=LAt_subset_GAt w δ R lam e₀ L n
  have hf:∀I∈T,f I=0:=by
    intro I hI
    simp only [f,row_terminal_empty hI,filter_empty,sum_empty]
  have hzero:∑I∈T,f I=0:=sum_eq_zero hf
  have hsum : ∑I∈G,f I=∑I∈G\T,f I:=by
    have hh:=sum_sdiff (f:=f) ht
    rw [hzero,add_zero] at hh
    exact hh.symm
  rw [←hsum]
  apply sum_congr rfl
  intro I hi
  rw [←sum_filter]
  have hset:S.filter (fun p=>p∈row w δ R lam e₀ I)=(row w δ R lam e₀ I).filter (fun p=>p∈S):=by
    ext p;simp only [mem_filter,and_comm]
  rw [hset]
  apply sum_congr rfl
  intro p hp
  have hcan:canExtend w δ R lam e₀ p I:=(mem_filter.mp (mem_filter.mp hp).1).2
  obtain ⟨_,_,_,_,_,_,_,_,hord,_⟩:=hcan
  have hnot:p∉I:=fun h=>lt_irrefl p (hord p h)
  change ΔWeight w (I++[p])*zList J w δ R M e₀ a (I++[p])=_
  rw [append_weight hnot]

/-- The genuine root selected list is present independently of sample,
and the mandatory h+1 terminal layer has no lists at all. -/
theorem GAt_root (w δ R lam:ℝ) (e₀:Bool) (L:LayerSample w):
    GAt w δ R lam e₀ L 0={[]} := by
  ext I
  rw [mem_GAt,mem_singleton]
  constructor
  · rintro ⟨h,_,_⟩
    exact List.length_eq_zero_iff.mp h
  · rintro rfl
    refine ⟨rfl,⟨R,cutoffBeta w δ,0,e₀,actual_walk_iff.mp Walk.root⟩,?_⟩
    intro i h
    simp at h

theorem GAt_after_height (w δ R lam:ℝ) (e₀:Bool) (L:LayerSample w):
    GAt w δ R lam e₀ L (DotJac20261227.Eq1946ActualSchemeFinite.height w+1)=∅:=by
  apply eq_empty_iff_forall_notMem.mpr
  intro I hI
  obtain ⟨hlen,⟨r,b,C,e,hp⟩,_⟩:=mem_GAt.mp hI
  have h:=walk_length (actual_walk_iff.mpr hp)
  change I.length ≤ DotJac20261227.Eq1946ActualSchemeFinite.height w at h
  omega

theorem Zlayer_after_height (J:ℕ) (w δ R lam M:ℝ) (e₀:Bool) (a:ℕ→ℤ) (L:LayerSample w):
    Zlayer J w δ R lam M e₀ a L (DotJac20261227.Eq1946ActualSchemeFinite.height w+1)=0 := by
  simp only [Zlayer,GAt_after_height,sum_empty]

#print axioms GAt_congr_below
#print axioms LAt_congr_below
#print axioms next_Zlayer
#print axioms GAt_root
#print axioms Zlayer_after_height
end
end DotJac20261227.DayThinNextExpectation231
