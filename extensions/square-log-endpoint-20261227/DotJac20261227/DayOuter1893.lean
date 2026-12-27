import DotJac20261227.DayExactOuterTree226
import DotJac20261227.DayRoot170

open Finset JacobsthalQueue.ExactOuterTree
open scoped BigOperators
namespace DotJac20261227.DayOuter1893
noncomputable section
open Classical

/-- The source's hit-then-sieve child is literally the next true node.
In particular the new endpoint is strict and repeated choices of the same
prime cannot occur. The score/candidate arrays are not abstract. -/
theorem child_is_next (Y : ℕ) (sel low Q : Finset ℕ) (a : ℕ→ℤ) {p : ℕ} (hp : p∈Q) :
    actualChild Y sel low Q a p =
      actualNode Y (insert p sel) low (Q.filter (·<p)) a := by
  apply Finset.ext
  intro n
  constructor
  · intro h
    have hsrc : n∈actualBase Y sel low a ∧
        leastHit Q (fun x j=>(j:ℤ)∣x-a j) n p := Finset.mem_filter.mp h
    have hb : n∈Finset.Icc (1:ℤ) Y ∧
        (∀ j∈sel,(j:ℤ)∣n-a j) ∧ ∀ j∈low,¬(j:ℤ)∣n-a j := Finset.mem_filter.mp hsrc.1
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨hb.1,?_,hb.2.2⟩,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with he|hq
      · subst j
        exact hsrc.2.2.1
      · exact hb.2.1 j hq
    · intro j hj
      exact hsrc.2.2.2 j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
  · intro h
    have hsrc : n∈actualBase Y (insert p sel) low a ∧
        noHit (Q.filter (·<p)) (fun x j=>(j:ℤ)∣x-a j) n := Finset.mem_filter.mp h
    have hb : n∈Finset.Icc (1:ℤ) Y ∧
        (∀ j∈insert p sel,(j:ℤ)∣n-a j) ∧ ∀ j∈low,¬(j:ℤ)∣n-a j := Finset.mem_filter.mp hsrc.1
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_filter.mpr ⟨hb.1,fun j hj=>hb.2.1 j (Finset.mem_insert_of_mem hj),hb.2.2⟩,
      hp,hb.2.1 p (Finset.mem_insert_self ..),fun j hj hlt=>hsrc.2 j (Finset.mem_filter.mpr ⟨hj,hlt⟩)⟩

def node (Y : ℕ) (sel low Q : Finset ℕ) (a : ℕ→ℤ) : ℝ :=
  (actualNode Y sel low Q a).card
def base (Y : ℕ) (sel low : Finset ℕ) (a : ℕ→ℤ) : ℝ :=
  (actualBase Y sel low a).card
def child (Y : ℕ) (sel low Q : Finset ℕ) (a : ℕ→ℤ) (p : ℕ) : ℝ :=
  node Y (insert p sel) low (Q.filter (·<p)) a

theorem real_recursion (Y : ℕ) (sel low Q : Finset ℕ) (a : ℕ→ℤ) :
    node Y sel low Q a + ∑ p ∈ Q,child Y sel low Q a p = base Y sel low a := by
  have hn := actual_node_recursion Y sel low Q a
  have hs : ∑ p ∈ Q,(actualChild Y sel low Q a p).card =
      ∑ p ∈ Q,(actualNode Y (insert p sel) low (Q.filter (·<p)) a).card :=
    sum_congr rfl fun p hp=>by rw [child_is_next Y sel low Q a hp]
  rw [hs] at hn
  unfold child node base
  exact_mod_cast hn

/-- A lower-type node retains every prime. Given only its reference
inequality (1888), its raw integer sieve obeys the local signed comparison.
The loss is computed from its actual base count and its base reference. -/
theorem even_step (Y : ℕ) (sel low Q : Finset ℕ) (a : ℕ→ℤ)
    (b r : ℝ) (ref : ℕ→ℝ) (h1888 : r ≤ b-∑ p∈Q,ref p) :
    (∑ p∈Q,(ref p-child Y sel low Q a p))-max 0 (b-base Y sel low a)
      ≤ node Y sel low Q a-r := by
  rw [sum_sub_distrib]
  linarith only [real_recursion Y sel low Q a,h1888,le_max_right 0 (b-base Y sel low a)]

/-- An upper-type node may drop actual prime rows. Since those rows are
nonnegative the signs in (1893) go the correct way; no abstract node-score
recursion is assumed. -/
theorem odd_step (Y : ℕ) (sel low Q T : Finset ℕ) (a : ℕ→ℤ)
    (hT : T⊆Q) (b r : ℝ) (ref : ℕ→ℝ) (h1888 : b-∑ p∈T,ref p ≤ r) :
    (∑ p∈T,(child Y sel low Q a p-ref p))-max 0 (base Y sel low a-b)
      ≤ r-node Y sel low Q a := by
  rw [sum_sub_distrib]
  have hs : ∑ p∈T,child Y sel low Q a p ≤ ∑ p∈Q,child Y sel low Q a p :=
    sum_le_sum_of_subset_of_nonneg hT (fun p _ _ => Nat.cast_nonneg _)
  linarith only [real_recursion Y sel low Q a,h1888,hs,le_max_right 0 (base Y sel low a-b)]

/-- No change of problem at the root: arbitrary low/active sets partitioning
the actual primes ≤z give precisely the positive-integer counting function N. -/
theorem root_is_true_count (Y : ℕ) (z : ℝ) (low Q : Finset ℕ) (A : ℕ→ℕ)
    (hcover : low∪Q=Nat.primesLE ⌊z⌋₊) :
    node Y ∅ low Q (fun p=>(A p:ℤ)) = (JacobsthalQueue.FinalBridge226.N Y z A:ℝ) := by
  let a : ℕ→ℤ := fun p=>(A p:ℤ)
  have prime_iff (p : ℕ) : p∈low∪Q ↔ Nat.Prime p ∧ (p:ℝ)≤z := by
    rw [hcover,Nat.mem_primesLE]
    constructor
    · rintro ⟨hb,hp⟩
      exact ⟨hp,(Nat.le_floor_iff' hp.ne_zero).mp hb⟩
    · rintro ⟨hp,hb⟩
      exact ⟨(Nat.le_floor_iff' hp.ne_zero).mpr hb,hp⟩
  have he (n : ℕ) : (n:ℤ)∈actualNode Y ∅ low Q a ↔
      n∈JacobsthalQueue.FinalBridge226.trueSurvivors Y z A := by
    simp only [actualNode,actualBase,noHit,JacobsthalQueue.FinalBridge226.trueSurvivors,
      mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨⟨hn1,hny⟩,_,hl⟩,hq⟩
      refine ⟨⟨by exact_mod_cast hn1,by exact_mod_cast hny⟩,?_⟩
      intro p hp hz hm
      have hd : (p:ℤ)∣(n:ℤ)-a p := Nat.modEq_iff_dvd.mp hm.symm
      rcases mem_union.mp ((prime_iff p).mpr ⟨hp,hz⟩) with hh | hh
      · exact hl p hh hd
      · exact hq p hh hd
    · rintro ⟨⟨hn1,hny⟩,hg⟩
      have hn (p : ℕ) (hp : p∈low∪Q) : ¬(p:ℤ)∣(n:ℤ)-a p := by
        have hh := (prime_iff p).mp hp
        intro hd
        exact hg p hh.1 hh.2 ((Nat.modEq_iff_dvd.mpr hd).symm)
      exact ⟨⟨⟨by exact_mod_cast hn1,by exact_mod_cast hny⟩,by simp,
        fun p hp=>hn p (mem_union_left _ hp)⟩,fun p hp=>hn p (mem_union_right _ hp)⟩
  have hset : actualNode Y ∅ low Q a =
      (JacobsthalQueue.FinalBridge226.trueSurvivors Y z A).image (fun n : ℕ=>(n:ℤ)) := by
    ext t
    constructor
    · intro h
      have hp : 1 ≤ t := (mem_Icc.mp (mem_filter.mp (mem_filter.mp h).1).1).1
      have ht : (t.toNat:ℤ)=t := Int.toNat_of_nonneg (by omega)
      exact mem_image.mpr ⟨t.toNat,(he _).mp (ht.symm ▸ h),ht⟩
    · intro h
      obtain ⟨n,hn,rfl⟩ := mem_image.mp h
      exact (he n).mpr hn
  change ((actualNode Y ∅ low Q a).card:ℝ)=_
  have hinj : Function.Injective (fun n : ℕ=>(n:ℤ)) := by
    intro x y he
    change (x:ℤ)=(y:ℤ) at he
    omega
  rw [hset,card_image_of_injective _ hinj]
  rfl

end
end DotJac20261227.DayOuter1893
