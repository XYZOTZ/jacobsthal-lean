import DotJac20261227.DayThinBetaIntervals230
import DotJac20261227.Eq1916WordRows

open Finset Real Filter
open scoped BigOperators
namespace DotJac20261227.DayThinBetaWalkFields230
open DotJac20261227.DayThinRetention230 DotJac20261227.DayThinActualRetention230
open DotJac20261227.DayThinRates230 DotJac20261227.DayThinBetaIntervals230
open DotJac20261227.MorningBetaMesh170 DotJac20261227.Eq1916WordRows
noncomputable section
open Classical

def pick (I : List ℕ) (j : ℕ) : ℕ := if h:j<I.length then I[j] else 0

lemma pick_valid {I : List ℕ} {j : ℕ} (hj:j<I.length) : pick I j=I[j] := by
  simp [pick,hj]

lemma pick_append_left (I : List ℕ) (p j : ℕ) (hj:j<I.length) :
    pick (I++[p]) j=pick I j := by
  have h' : j<(I++[p]).length := by simp;omega
  rw [pick_valid h',pick_valid hj,List.getElem_append_left hj]

lemma pick_append_last (I : List ℕ) (p : ℕ) :
    pick (I++[p]) I.length=p := by
  rw [pick_valid (by simp),List.getElem_append_right (by omega)]
  simp

lemma sum_append_left (I : List ℕ) (p : ℕ) (β : ℕ→ℝ) (n:ℕ) (hn:n≤I.length) :
    (∑ i ∈ range n, β (pick (I++[p]) i))=∑ i ∈ range n,β (pick I i) := by
  apply sum_congr rfl
  intro i hi
  rw [pick_append_left I p i ((mem_range.mp hi).trans_le hn)]

/-- Extract all genuine source prefixes at once. No independent order,
odd admission, rate sum or radius identity is imposed. -/
theorem walk_index_fields {P:Finset ℕ} {β c:ℕ→ℝ} {R B g A v:ℝ} {h:ℕ} {e₀:Bool}
    {I:List ℕ} {r b C:ℝ} {e:Bool}
    (path:Walk P β c R B g A v h e₀ I r b C e) :
    (∀j<I.length,pick I j∈P) ∧
    (∀j k:ℕ,j<k→k<I.length→pick I k<pick I j) ∧
    (∀j<I.length,bitAt e₀ j=false→
      3*β (pick I j)<R-∑i∈range j,β (pick I i)) ∧
    r=R-∑i∈range I.length,β (pick I i) ∧
    C=∑i∈range I.length,c (pick I i) ∧ e=bitAt e₀ I.length := by
  induction path with
  | root => simp [bitAt]
  | @step I r b C e p path hn ht hp hord hkeep ih =>
      obtain ⟨hmem,hord',hodd,hr,hC,he⟩:=ih
      have hlen:(I++[p]).length=I.length+1:=by simp
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      · intro j hj
        rw [hlen] at hj
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt|heq
        · rw [pick_append_left I p j hlt]
          exact hmem j hlt
        · subst j
          rw [pick_append_last]
          exact hp
      · intro j k hj hk
        rw [hlen] at hk
        have hj' : j<I.length:=by omega
        rw [pick_append_left I p j hj']
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt|heq
        · rw [pick_append_left I p k hlt]
          exact hord' j k hj hlt
        · subst k
          rw [pick_append_last,pick_valid hj']
          exact hord _ (List.getElem_mem hj')
      · intro j hj hb
        rw [hlen] at hj
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt|heq
        · rw [pick_append_left I p j hlt,sum_append_left I p β j hlt.le]
          exact hodd j hlt hb
        · subst j
          rw [pick_append_last,sum_append_left I p β I.length le_rfl,←hr]
          rcases hkeep with htrue|ho
          · rw [←he,htrue] at hb
            contradiction
          · exact ho
      · rw [hlen,Finset.sum_range_succ,sum_append_left I p β I.length le_rfl,pick_append_last]
        linarith only [hr]
      · rw [hlen,Finset.sum_range_succ,sum_append_left I p c I.length le_rfl,pick_append_last,hC]
      · rw [hlen,bitAt,he]

/-- Rectangular inflation by at most 1/4 of the initial shift per
entire path makes every continuous odd step legal. -/
theorem odd_rectangle {P:Finset ℕ} {a b c:ℕ→ℝ} {R B g A v σ η:ℝ} {h:ℕ} {e₀:Bool}
    {I:List ℕ} {r bcut C:ℝ} {e:Bool}
    (path:Walk P a c R B g A v h e₀ I r bcut C e)
    (hη:0≤η) (herr:∀p∈P,0≤b p-a p ∧ b p-a p≤η)
    (hshift:((I.length:ℝ)+3)*η≤σ) :
    ∀j<I.length,bitAt e₀ j=false→
      3*b (pick I j)≤R+σ-∑i∈range j,b (pick I i) := by
  obtain ⟨hmem,_,hodd,_,_,_⟩:=walk_index_fields path
  intro j hj hbit
  have hsum :
      (∑i∈range j,(b (pick I i)-a (pick I i)))≤(j:ℝ)*η := by
    calc
      _≤(∑_i∈range j,η):=sum_le_sum fun i hi=>(herr _ (hmem i ((mem_range.mp hi).trans hj))).2
      _=_:=by simp
  rw [sum_sub_distrib] at hsum
  have hle : ((j:ℝ)+3)*η≤σ :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show j+3≤I.length+3 by omega)) hη).trans hshift
  linarith only [hodd j hj hbit,hsum,hle,(herr _ (hmem j hj)).2]

/-- Exact radius and all-prefix error of a continuous rectangle, by
the ordered beta intervals and the accumulated true widths. -/
theorem real_radius_error {P:Finset ℕ} {a b c:ℕ→ℝ} {R B g A v σ η:ℝ} {h:ℕ} {e₀:Bool}
    {I:List ℕ} {r bcut C:ℝ} {e:Bool}
    (path:Walk P a c R B g A v h e₀ I r bcut C e)
    (hη:0≤η) (herr:∀p∈P,0≤b p-a p ∧ b p-a p≤η)
    (hshift:2*(I.length:ℝ)*η≤σ)
    (u:ℕ→ℝ) (hu:∀j<I.length,a (pick I j)≤u j∧u j≤b (pick I j)) :
    ∀j≤I.length,
      σ/2≤(R+σ-∑i∈range j,u i)-(R-∑i∈range j,a (pick I i)) ∧
      (R+σ-∑i∈range j,u i)-(R-∑i∈range j,a (pick I i))≤σ := by
  obtain ⟨hmem,_,_,_,_,_⟩:=walk_index_fields path
  intro j hj
  have hs0 : 0≤∑i∈range j,(u i-a (pick I i)) :=
    sum_nonneg fun i hi=>sub_nonneg.mpr (hu i ((mem_range.mp hi).trans_le hj)).1
  have hs1 : (∑i∈range j,(u i-a (pick I i)))≤(j:ℝ)*η := by
    calc
      _≤(∑_i∈range j,η):=sum_le_sum fun i hi=>by
        have hlt: i<I.length:=(mem_range.mp hi).trans_le hj
        linarith only [(hu i hlt).2,(herr _ (hmem i hlt)).2]
      _=_:=by simp
  rw [sum_sub_distrib] at hs0 hs1
  have hjη:(j:ℝ)*η≤(I.length:ℝ)*η:=mul_le_mul_of_nonneg_right
    (by exact_mod_cast hj) hη
  constructor <;> linarith only [hs0,hs1,hjη,hshift]

#print axioms walk_index_fields
#print axioms odd_rectangle
#print axioms real_radius_error
end
end DotJac20261227.DayThinBetaWalkFields230
