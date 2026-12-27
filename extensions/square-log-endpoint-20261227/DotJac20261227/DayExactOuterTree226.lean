import Mathlib
open Finset
open scoped BigOperators
namespace JacobsthalQueue.ExactOuterTree
noncomputable section
open Classical

def noHit {ι : Type*} (Q : Finset ℕ) (hit : ι→ℕ→Prop) (n : ι) : Prop :=
    ∀ p ∈ Q,¬hit n p

def leastHit {ι : Type*} (Q : Finset ℕ) (hit : ι→ℕ→Prop) (n : ι) (p : ℕ) : Prop :=
    p ∈ Q ∧ hit n p ∧ ∀ q ∈ Q,q < p → ¬hit n q

theorem leastHit_unique {ι : Type*} (Q : Finset ℕ) (hit : ι→ℕ→Prop)
    (n : ι) (p q : ℕ) (hp : leastHit Q hit n p) (hq : leastHit Q hit n q) :
    p=q := by
  rcases lt_trichotomy p q with h|h|h
  · exact False.elim (hq.2.2 p hp.1 h hp.2.1)
  · exact h
  · exact False.elim (hp.2.2 q hq.1 h hq.2.1)

theorem exact_one_step {ι : Type*} (Q : Finset ℕ) (hit : ι→ℕ→Prop) (n : ι) :
    (if noHit Q hit n then 1 else 0)+
      ∑ p ∈ Q,(if leastHit Q hit n p then 1 else 0)=(1:ℕ) := by
  by_cases hn : noHit Q hit n
  · simp only [hn,ite_true]
    have he : ∑ p ∈ Q,(if leastHit Q hit n p then 1 else 0)=(0:ℕ) := by
      apply sum_eq_zero
      intro p hp
      simp [show ¬leastHit Q hit n p from fun h=>hn p hp h.2.1]
    rw [he,add_zero]
  · simp only [hn,ite_false,zero_add]
    let H := Q.filter (hit n)
    have hH : H.Nonempty := by
      unfold noHit at hn
      push Not at hn
      obtain ⟨p,hp,h⟩ := hn
      exact ⟨p,mem_filter.mpr ⟨hp,h⟩⟩
    let m := H.min' hH
    have hm := mem_filter.mp (H.min'_mem hH)
    have hmin : leastHit Q hit n m := by
      refine ⟨hm.1,hm.2,?_⟩
      intro q hq hql hh
      exact (not_lt_of_ge (H.min'_le q (mem_filter.mpr ⟨hq,hh⟩))) hql
    rw [sum_eq_single m]
    · simp [hmin]
    · intro p hp hne
      simp [show ¬leastHit Q hit n p from fun h=>hne (leastHit_unique Q hit n p m h hmin)]
    · intro h;exact False.elim (h hm.1)

theorem exact_1892_card {ι : Type*} (A : Finset ι) (Q : Finset ℕ) (hit : ι→ℕ→Prop) :
    (A.filter (noHit Q hit)).card +
      ∑ p ∈ Q,(A.filter fun n=>leastHit Q hit n p).card=A.card := by
  have h1 (p : ℕ) : ((A.filter fun n=>leastHit Q hit n p).card:ℕ)=
      ∑ n ∈ A,if leastHit Q hit n p then 1 else 0 := by rw [←sum_filter];simp
  have h2 : (A.filter (noHit Q hit)).card=∑ n ∈ A,if noHit Q hit n then 1 else 0 := by
    rw [←sum_filter]
    simp
  rw [h2,sum_congr rfl (fun p _=>h1 p),sum_comm,←sum_add_distrib]
  simp only [exact_one_step,sum_const,nsmul_eq_mul,mul_one]; norm_cast

/-- Actual root/child counts for arbitrary forbidden residue classes.
All selected prime hit checks, smaller-prime exclusions and the cutoff
are in a single original integer interval. The least newly hit prime
is the exact child label. -/
def actualBase (Y : ℕ) (selected low : Finset ℕ) (a : ℕ→ℤ) : Finset ℤ :=
    (Finset.Icc (1:ℤ) Y).filter fun n=>
      (∀ p ∈ selected,(p:ℤ) ∣ n-a p) ∧ (∀ p ∈ low,¬(p:ℤ) ∣ n-a p)
def actualNode (Y : ℕ) (selected low active : Finset ℕ) (a : ℕ→ℤ) : Finset ℤ :=
    (actualBase Y selected low a).filter (noHit active (fun n p=>(p:ℤ) ∣ n-a p))
def actualChild (Y : ℕ) (selected low active : Finset ℕ) (a : ℕ→ℤ) (p : ℕ) : Finset ℤ :=
    (actualBase Y selected low a).filter (fun n=>leastHit active (fun n p=>(p:ℤ) ∣ n-a p) n p)
theorem actual_node_recursion (Y : ℕ) (selected low active : Finset ℕ) (a : ℕ→ℤ) :
    (actualNode Y selected low active a).card+
      ∑ p ∈ active,(actualChild Y selected low active a p).card =
        (actualBase Y selected low a).card :=
  exact_1892_card _ _ _

/-- The signed errors already contain the exact normalized M_d weight.
A branch uses the local 1888/1892 inequality with all retained children;
a stop keeps its actual signed surplus. No assumption on global depth. -/
inductive SignedTree
  | stop (value : ℝ)
  | node (value loss : ℝ) (k : ℕ) (children : Fin k→SignedTree)

def SignedTree.value : SignedTree→ℝ
  | .stop v => v
  | .node v _ _ _ => v

def SignedTree.localOK : SignedTree→Prop
  | .stop _ => True
  | .node v e k ch => v≥ (∑ i : Fin k,(ch i).value)-e ∧ ∀ i,(ch i).localOK

def SignedTree.stopSum : SignedTree→ℝ
  | .stop v => v
  | .node _ _ k ch => ∑ i : Fin k,(ch i).stopSum

def SignedTree.lossSum : SignedTree→ℝ
  | .stop _ => 0
  | .node _ e k ch => e+∑ i : Fin k,(ch i).lossSum

/-- Exact finite tree telescope corresponding to (1893), from local signed
inequalities. This is a general lemma applicable to the actual growing
tree once its geometric hypotheses and analytic terminal controls hold. -/
theorem SignedTree.telescope (t : SignedTree) (h : t.localOK) :
    t.stopSum-t.lossSum ≤ t.value := by
  induction t with
  | stop v => simp [SignedTree.stopSum,SignedTree.lossSum,SignedTree.value]
  | node v e k ch ih =>
    simp only [SignedTree.localOK] at h
    simp only [SignedTree.stopSum,SignedTree.lossSum,SignedTree.value]
    have he := sum_le_sum (s:=(Finset.univ : Finset (Fin k))) (fun i _=>ih i (h.2 i))
    rw [sum_sub_distrib] at he
    linarith only [he,h.1]

end
end JacobsthalQueue.ExactOuterTree



