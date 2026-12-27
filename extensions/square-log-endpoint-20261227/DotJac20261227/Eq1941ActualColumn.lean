import DotJac20261227.Eq1941Integrated
import ConditionedColumn160

open Filter Finset
open scoped BigOperators
namespace DotJac20261227.Eq1941ActualColumn
noncomputable section
open JacobsthalQueue.ColumnJointMoments JacobsthalQueue.ConditionedColumn
open DotJac20261227.Eq1941ActualCRT DotJac20261227.Eq1941Integrated DotJac20261227.Bonferroni177

def actualSmall (J : ℕ) (A : Finset ℕ) (a : ℕ→ℕ) :=
  (range J).filter (fun n=>∀t∈A,¬n≡a t [MOD t])

theorem actual_column_crt {P : Type*} [Fintype P] [DecidableEq P]
    (q : P→ℕ) (hq : ∀p,0<q p) (I : Finset P) (fixed : ∀p,Fin (q p))
    (hc : ∀p∈I,∀s∈I,p≠s→(q p).Coprime (q s)) :
    ∃b:ℕ,∀n:ℕ,n≡b [MOD ∏p∈I,q p] ↔ ∀p∈I,n%q p=(fixed p).val := by
  have hpair : Set.Pairwise (I:Set P) (fun p s=> (q p).Coprime (q s)) := by
    intro p hp s hs hn
    exact hc p hp s hs hn
  let z:=Nat.chineseRemainderOfFinset (fun p => (fixed p).val) q I
    (fun p _=>(hq p).ne') hpair
  refine ⟨z.val,?_⟩
  intro n
  constructor
  · intro hn p hp
    have hh : n≡z.val [MOD q p] := hn.of_dvd (dvd_prod_of_mem q hp)
    have h' := hh.trans (z.property p hp)
    change n%q p=(fixed p).val % q p at h'
    exact h'.trans (Nat.mod_eq_of_lt (fixed p).isLt)
  · intro hx
    apply modEq_product I q hc
    intro p hp
    have h' := z.property p hp
    change z.val%q p=(fixed p).val % q p at h'
    exact (hx p hp).trans ((h'.trans (Nat.mod_eq_of_lt (fixed p).isLt)).symm)

theorem true_column_count {P : Type*} [Fintype P] [DecidableEq P] (N : ℕ) :
    ∀ᶠ v : ℝ in atTop, ∀ (J : ℕ) (A : Finset ℕ) (a : ℕ→ℕ),
    (∀p∈A,p.Prime ∧ (p:ℝ)≤Real.exp v) →
    ∀ (q : P→ℕ), (∀p,0<q p) →
    ∀ (I : Finset P), (∀p∈I,∀t∈I,p≠t→(q p).Coprime (q t)) →
    (∀s∈A,∀p∈I,s.Coprime (q p)) →
    Real.exp (v*(v/Real.sqrt (Real.log v))/4) ≤ (J:ℝ)/(∏p∈I,(q p:ℝ)) →
    ∀fixed : ∀p,Fin (q p),
      |((hitPositions (actualSmall J A a) q I fixed).card:ℝ)-
        ((J:ℝ)*(∏t∈A,(1-(t:ℝ)⁻¹)))/(∏p∈I,(q p:ℝ))| ≤
        Real.exp (-(N:ℝ)*v)*((J:ℝ)*(∏t∈A,(1-(t:ℝ)⁻¹)))/(∏p∈I,(q p:ℝ)) := by
  classical
  filter_upwards [true_sieved_progression N] with v h
  intro J A a hA q hq I hc hs hlarge fixed
  let d:=∏p∈I,q p
  have hd : 0<d := prod_pos (fun p _=>hq p)
  have hdc : ∀s∈A,d.Coprime s := fun s hs' =>
    (Nat.coprime_prod_right_iff.mpr (hs s hs')).symm
  obtain ⟨b,hb⟩ := actual_column_crt q hq I fixed hc
  have hset :
      hitPositions (actualSmall J A a) q I fixed =
        (prog J d b).filter (fun n=>∀t∈A,¬n≡a t [MOD t]) := by
    ext n
    simp only [hitPositions,actualSmall,prog,mem_filter]
    rw [hb]
    tauto
  have hzero (n : ℕ) : (hitSet A (fun t n=>n≡a t [MOD t]) n).card=0 ↔
      ∀t∈A,¬n≡a t [MOD t] := by
    rw [card_eq_zero]
    simp [hitSet,Finset.filter_eq_empty_iff]
  have hmass : (survivingMass A (prog J d b) (fun _ => 1) (fun t n=>n≡a t [MOD t])) =
      ((hitPositions (actualSmall J A a) q I fixed).card:ℝ) := by
    unfold survivingMass
    simp_rw [hzero]
    rw [← sum_filter,← hset]
    simp
  have hlocal := h J d b hd (by simpa [d] using hlarge) A hA hdc a
  rw [hmass] at hlocal
  convert hlocal using 1 <;> simp only [d,Nat.cast_prod] <;> ring

end
end DotJac20261227.Eq1941ActualColumn
#print axioms DotJac20261227.Eq1941ActualColumn.actual_column_crt
#print axioms DotJac20261227.Eq1941ActualColumn.true_column_count