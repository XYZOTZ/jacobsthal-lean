import DotJac20261227.DayPathFamilies170
import DotJac20261227.DayLossPartition170

open Finset
open scoped BigOperators
namespace DotJac20261227.DayProductTraceMass170
open DotJac20261227.DayPathFamilies170 DotJac20261227.DayLossPartition170
open DotJac20261227.DayFirstStop170
noncomputable section
open Classical

def primeProduct (s : Finset ℕ) := ∏ p∈ s,p

theorem prime_dvd_selected {p : ℕ} (hp : p.Prime) (s : Finset ℕ)
    (hpr : ∀ q∈ s,q.Prime) (hprod : p∣primeProduct s) : p∈ s := by
  induction s using Finset.induction_on with
  | empty =>
    have h := Nat.dvd_one.mp (show p∣1 by simpa [primeProduct] using hprod)
    exact (hp.ne_one h).elim
  | insert q s hq ih =>
    rw [primeProduct,prod_insert hq] at hprod
    rcases hp.dvd_mul.mp hprod with hd|hd
    · have hq' := hpr q (mem_insert_self _ _)
      rcases (Nat.dvd_prime hq').mp hd with h1|he
      · exact (hp.ne_one h1).elim
      · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert.mpr (Or.inr (ih (fun r hr=> hpr r (mem_insert_of_mem hr)) hd))

/-- Products of distinct selected primes reconstruct exactly their selected
sets; in particular a weight over genuine selected sets is not inadvertently
counted twice when passing to the arithmetic d-indexed family. -/
theorem prime_product_inj {s t : Finset ℕ} (hs : ∀ p∈ s,p.Prime) (ht : ∀ p∈ t,p.Prime)
    (h : primeProduct s=primeProduct t) : s=t := by
  ext p
  constructor
  · intro hp
    have hpd : p∣primeProduct s := dvd_prod_of_mem (fun p:ℕ=> p) hp
    rw [h] at hpd
    exact prime_dvd_selected (hs p hp) t ht hpd
  · intro hp
    have hpd : p∣primeProduct t := dvd_prod_of_mem (fun p:ℕ=> p) hp
    rw [←h] at hpd
    exact prime_dvd_selected (ht p hp) s hs hpd

theorem product_key_inj (stop : Stop) (rows : Rows) (hrows : ∀ s Q,rows s Q⊆ Q)
    (all : Finset ℕ) (n : ℕ) (term : Bool) (hpr : ∀ p∈ all,p.Prime) :
    Set.InjOn (fun a : State => (a.1.card,primeProduct a.1)) ↑(visit stop rows term n ∅ all true) := by
  intro a ha b hb he
  apply selected_inj stop rows hrows term n ∅ all true (disjoint_empty_left _) ha hb
  have hA : ∀ p∈ a.1,p.Prime := by
    intro p hp
    exact hpr p (by simpa using (visit_bounds stop rows hrows term n ∅ all true ha).2.1 hp)
  have hB : ∀ p∈ b.1,p.Prime := by
    intro p hp
    exact hpr p (by simpa using (visit_bounds stop rows hrows term n ∅ all true hb).2.1 hp)
  exact prime_product_inj hA hB (congrArg Prod.snd he)

theorem weight_product (s : Finset ℕ) : weight s=1/(primeProduct s:ℝ) := by
  rw [weight_eq_inverse]
  simp only [primeProduct,Nat.cast_prod]

/-- Pass the weight of a real visited subfamily to the exact product
envelope by length, as in (1916). Every product membership must be supplied
from the actual trace; no first-terminal selection is presumed. -/
theorem actual_weight_le_product_envelope (stop : Stop) (rows : Rows) (hrows : ∀ s Q,rows s Q⊆ Q)
    (all : Finset ℕ) (fuel cap : ℕ) (term : Bool) (hpr : ∀ p∈ all,p.Prime)
    (H : Finset State) (hsub : H⊆ visit stop rows term fuel ∅ all true) (P : ℕ→Finset ℕ)
    (hmem : ∀ a∈ H,a.1.card≤ cap ∧ primeProduct a.1∈ P a.1.card) :
    (∑ a∈ H,weight a.1)≤∑ n∈ range (cap+1),∑ d∈ P n,1/(d:ℝ) := by
  let key := fun a : State => (a.1.card,primeProduct a.1)
  let U := (range (cap+1)).biUnion (fun n=>(P n).image (fun d=>(n,d)))
  have hkey : Set.InjOn key ↑H := by
    intro a ha b hb he
    exact product_key_inj stop rows hrows all fuel term hpr (hsub ha) (hsub hb) he
  have hU : H.image key⊆ U := by
    intro a ha
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
    obtain ⟨hn,hd⟩ := hmem s hs
    exact mem_biUnion.mpr ⟨s.1.card,mem_range.mpr (Nat.lt_succ_of_le hn),
      mem_image.mpr ⟨primeProduct s.1,hd,rfl⟩⟩
  calc
    _=∑ a∈ H.image key,1/(a.2:ℝ) := by
      rw [sum_image hkey]
      exact sum_congr rfl fun a _=> weight_product a.1
    _≤∑ a∈ U,1/(a.2:ℝ) := sum_le_sum_of_subset_of_nonneg hU (fun _ _ _=> by positivity)
    _=_ := by
      unfold U
      rw [sum_biUnion]
      · apply sum_congr rfl
        intro n _
        rw [sum_image]
        intro a _ b _ h
        exact congrArg Prod.snd h
      · intro n hn m hm hnm
        apply disjoint_left.mpr
        intro a ha hb
        obtain ⟨x,_,hx⟩ := mem_image.mp ha
        obtain ⟨y,_,hy⟩ := mem_image.mp hb
        exact hnm (congrArg Prod.fst (hx.trans hy.symm))

end
end DotJac20261227.DayProductTraceMass170
