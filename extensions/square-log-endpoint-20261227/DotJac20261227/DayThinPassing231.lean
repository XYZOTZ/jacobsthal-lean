import DotJac20261227.DayThinMomentRows231
import DotJac20261227.DayThinPrefixLaw231
import DotJac20261227.DayFirstFailure231

open Finset Real Filter
open scoped BigOperators
namespace DotJac20261227.DayThinPassing231
open DotJac20261227.DayThinActualFamily231 DotJac20261227.DayThinNextExpectation231
open DotJac20261227.DayThinPrefixLaw231 DotJac20261227.DayThinLayer231
open DotJac20261227.DayThinObservables231 DotJac20261227.DayThinMomentRows231
open DotJac20261227.Eq1946ActualSchemeFinite (height testP x Δ)
open DotJac20261227.DayBernoulli231 DotJac20261227.DayFirstFailure231
noncomputable section
open Classical

def groupGood (w:ℝ) (L:LayerSample w) (i:LayerIx w):Prop :=
    ∀z:ℤ,∑p∈(L i).filter (fun p=>⌊log (x w p)⌋=z),Δ w p/(p:ℝ)  ≤  3

def Wpass (J:ℕ) (w δ R lam M:ℝ) (e₀:Bool) (a:ℕ → ℕ) (L:LayerSample w) (n:ℕ):Prop :=
    |Wobs J w (fun q=>(a q:ℤ)) (GAt w δ R lam e₀ L n)-M*sPrime w (GAt w δ R lam e₀ L n)|  ≤  M/w^6 ∧
    |Wobs J w (fun q=>(a q:ℤ)) (LAt w δ R lam e₀ L n)-M*sPrime w (LAt w δ R lam e₀ L n)|  ≤  M/w^6

def Hpass (J:ℕ) (w δ R lam M:ℝ) (e₀:Bool) (a:ℕ → ℕ) (L:LayerSample w) (n:ℕ):Prop :=
    ∀t∈testP w δ,∀b:ℕ,b < t → Hobs J w (fun q=>(a q:ℤ)) (parents w δ R lam e₀ L n t) t b  ≤  M*w^25

/-- Exactly the already-passed prefix of the original tests. Depth n
uses only the n selected layers, including all W and H tests up to that
depth; height+1 is an artificial zero-score terminal, not a new test. -/
def passed (J:ℕ) (w δ R lam M:ℝ) (e₀:Bool) (a:ℕ → ℕ) (L:LayerSample w) (n:ℕ):Prop :=
    (∀i:LayerIx w,i.val < n  → groupGood w L i) ∧
    ∀k:ℕ,k  ≤  n → k  ≤  height w → Wpass J w δ R lam M e₀ a L k ∧
      (k < height w  →  Hpass J w δ R lam M e₀ a L k)

lemma passed_mono {J:ℕ} {w δ R lam M:ℝ} {e₀:Bool} {a:ℕ → ℕ} {L:LayerSample w}
    {m n:ℕ} (hm:m  ≤  n) (h:passed J w δ R lam M e₀ a L n) :passed J w δ R lam M e₀ a L m:=
  ⟨fun i hi=>h.1 i (hi.trans_le hm),fun k hk hk'=>h.2 k (hk.trans hm) hk'⟩

lemma passed_height_eq {J:ℕ} {w δ R lam M:ℝ} {e₀:Bool} {a:ℕ → ℕ} {L:LayerSample w} :
    passed J w δ R lam M e₀ a L (height w+1) ↔ passed J w δ R lam M e₀ a L (height w) := by
  constructor
  · exact passed_mono (Nat.le_succ _)
  · intro h
    exact ⟨fun i _=>h.1 i i.isLt,fun k _ hk=>h.2 k hk hk⟩

lemma passed_congr {J:ℕ} {w δ R lam M:ℝ} {e₀:Bool} {a:ℕ → ℕ} {L L':LayerSample w} {n:ℕ}
    (h:∀i:LayerIx w,i.val < n → L i=L' i):
    passed J w δ R lam M e₀ a L n ↔ passed J w δ R lam M e₀ a L' n := by
  have hW (k:ℕ) (hk:k  ≤  n):Wpass J w δ R lam M e₀ a L k ↔ Wpass J w δ R lam M e₀ a L' k:=by
    unfold Wpass
    rw [GAt_congr_below (fun i hi=>h i (hi.trans_le hk)),LAt_congr_below (fun i hi=>h i (hi.trans_le hk))]
  have hH (k:ℕ) (hk:k  ≤  n):Hpass J w δ R lam M e₀ a L k ↔ Hpass J w δ R lam M e₀ a L' k:=by
    unfold Hpass parents
    rw [GAt_congr_below (fun i hi=>h i (hi.trans_le hk))]
  have hg (i:LayerIx w) (hi:i.val < n):groupGood w L i ↔ groupGood w L' i:=by unfold groupGood;rw [h i hi]
  constructor
  · intro hp
    exact ⟨fun i hi=>(hg i hi).mp (hp.1 i hi),fun k hk hkh=>
      ⟨(hW k hk).mp (hp.2 k hk hkh).1,fun hlt=>(hH k hk).mp ((hp.2 k hk hkh).2 hlt)⟩⟩
  · intro hp
    exact ⟨fun i hi=>(hg i hi).mpr (hp.1 i hi),fun k hk hkh=>
      ⟨(hW k hk).mpr (hp.2 k hk hkh).1,fun hlt=>(hH k hk).mpr ((hp.2 k hk hkh).2 hlt)⟩⟩

lemma Zlayer_congr {J:ℕ} {w δ R lam M:ℝ} {e₀:Bool} {a:ℕ → ℤ} {L L':LayerSample w} {n:ℕ}
    (h:∀i:LayerIx w,i.val < n → L i=L' i):
    Zlayer J w δ R lam M e₀ a L n=Zlayer J w δ R lam M e₀ a L' n:=by
  unfold Zlayer
  rw [GAt_congr_below h]

lemma replace_agree_before {w:ℝ} (L:LayerSample w) (i j:LayerIx w) (S:Finset ℕ) (h:j.val < i.val):
    replaceLayer L i S j=L j:=by
  have hne:j≠i:=fun he=>by subst j;exact lt_irrefl _ h
  unfold replaceLayer
  rw [ite_eq_right hne]

lemma past_future_empty {w δ:ℝ} {A:Selection w} (i:LayerIx w)
    (hA:A⊆past w δ i) (j:LayerIx w) (hj:¬j.val < i.val):layerSample w δ A j=∅:=by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  exact hj (mem_filter.mp (hA (mem_filter.mp hp).2)).2

lemma passed_past_group {J:ℕ} {w δ R lam M:ℝ} {e₀:Bool} {a:ℕ → ℕ} {A:Selection w} (i:LayerIx w)
    (hA:A⊆past w δ i) (hp:passed J w δ R lam M e₀ a (layerSample w δ A) i.val):
    ∀j:LayerIx w,groupGood w (layerSample w δ A) j:=by
  intro j
  by_cases hj:j.val < i.val
  · exact hp.1 j hj
  · unfold groupGood
    rw [past_future_empty i hA j hj]
    intro z
    simp

def omega (w δ:ℝ):Finset (Selection w):=(population w δ).powerset

def probability (w δ:ℝ) (S:Selection w):ℝ:= weight (population w δ) (prob w) S

def Event (J:ℕ) (w δ R lam M:ℝ) (e₀:Bool) (a:ℕ → ℕ) (n:ℕ):Finset (Selection w):=
    (omega w δ).filter fun S=>passed J w δ R lam M e₀ a (layerSample w δ S) n

lemma Event_subset (J:ℕ) (w δ R lam M:ℝ) (e₀:Bool) (a:ℕ → ℕ) (n:ℕ):
    Event J w δ R lam M e₀ a n⊆omega w δ:=filter_subset ..

lemma Event_nested (J:ℕ) (w δ R lam M:ℝ) (e₀:Bool) (a:ℕ → ℕ) {m n:ℕ} (h:m  ≤  n):
    Event J w δ R lam M e₀ a n⊆Event J w δ R lam M e₀ a m:=fun _S hS=>
      mem_filter.mpr ⟨(mem_filter.mp hS).1,passed_mono h (mem_filter.mp hS).2⟩

lemma Event_height (J:ℕ) (w δ R lam M:ℝ) (e₀:Bool) (a:ℕ → ℕ):
    Event J w δ R lam M e₀ a (height w+1)=Event J w δ R lam M e₀ a (height w):=by
  ext S
  simp only [Event,mem_filter,passed_height_eq]

/-- Exact integration of a passed-prefix inequality via the true
conditional layer law. The RHS is an earlier-prefix statistic; no
conditioning on future good outcomes is needed. -/
theorem integrate_conditional {w δ:ℝ} (i:LayerIx w)
    (F G:LayerSample w → ℝ)
    (hF:∀L L':LayerSample w,(∀j:LayerIx w,j.val  ≤  i.val → L j=L' j) → F L=F L')
    (hG:∀L L':LayerSample w,(∀j:LayerIx w,j.val < i.val → L j=L' j) → G L=G L')
    (hθ:∀a∈population w δ,0  ≤  prob w a ∧ prob w a  ≤  1)
    (hlocal:∀A∈(past w δ i).powerset,
      (∑B∈(testP w δ).powerset,weight (testP w δ) (fun p=>(Δ w p)⁻¹) B*
          F (replaceLayer (layerSample w δ A) i B))  ≤  G (layerSample w δ A)):
    (∑S∈omega w δ,probability w δ S*F (layerSample w δ S))  ≤ 
      ∑S∈omega w δ,probability w δ S*G (layerSample w δ S) := by
  unfold omega probability
  rw [actual_layer_integral i F hF,actual_layer_integral i G (fun L L' h=>hG L L' (fun j hj=>h j hj.le))]
  apply sum_le_sum
  intro A hA
  have hsub:past w δ i⊆population w δ:=filter_subset ..
  have hP:0  ≤  weight (past w δ i) (prob w) A:=weight_nonneg _ _ (fun a ha=>hθ a (hsub ha)) (mem_powerset.mp hA)
  apply mul_le_mul_of_nonneg_left _ hP
  have he (B:Finset ℕ):G (replaceLayer (layerSample w δ A) i B)=G (layerSample w δ A):=
    hG _ _ (fun j hj=>replace_agree_before _ i j B hj)
  simp only [he,←sum_mul,DotJac20261227.DayBernoulli231.normalize,one_mul]
  exact hlocal A hA

lemma integral_event (J:ℕ) (w δ R lam M:ℝ) (e₀:Bool) (a:ℕ → ℕ) (n:ℕ) (f:LayerSample w → ℝ):
    integral (probability w δ) (Event J w δ R lam M e₀ a n) (fun S=>f (layerSample w δ S))=
      ∑S∈omega w δ,probability w δ S*(if passed J w δ R lam M e₀ a (layerSample w δ S) n then f (layerSample w δ S) else 0):=by
  unfold integral Event
  rw [sum_filter]
  apply sum_congr rfl
  intro S _
  split <;> simp_all

#print axioms passed_congr
#print axioms Zlayer_congr
#print axioms passed_past_group
#print axioms Event_nested
#print axioms Event_height
#print axioms integrate_conditional
#print axioms integral_event
end
end DotJac20261227.DayThinPassing231
