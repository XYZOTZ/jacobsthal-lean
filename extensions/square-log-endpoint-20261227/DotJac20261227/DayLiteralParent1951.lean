import DotJac20261227.DayCommonActual1951
import DotJac20261227.Eq1946SmallLiteralSource
import OAI.NumberTheory.Jacobsthal.Partitions.SourceLabelCount
import OAI.NumberTheory.Jacobsthal.Estimates.ParentProgression

open Real Finset JacobsthalQueue.ExactOuterTree JacobsthalQueue.FinalBridge226
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open scoped BigOperators
namespace DotJac20261227.DayLiteralParent1951
open DotJac20261227.DayCommonJ1951 DotJac20261227.Eq1950SharedCRT
open DotJac20261227.DayCommonActual1951
open DotJac20261227.DayOuter1893 DotJac20261227.CloudBaseSieve170
open DotJac20261227.Eq1946SmallLiteralSource
open ErdosInverseCells ErdosInverseHits ErdosModulusRelative ErdosInverseCounts ProgressionSmallSieve
noncomputable section
open Classical

theorem cofactor_coprime_parent (S : Finset ℕ) (p : ℕ)
    (hS : ∀t∈ S,t.Prime) (hp : p.Prime) (hn : p∉ S) :
    (∏t∈ S,t).Coprime p := by
  apply Nat.Coprime.symm
  apply Nat.Coprime.prod_right
  intro t ht
  exact (Nat.coprime_primes hp (hS t ht)).mpr (fun h=> hn (h ▸ ht))

/-- The coordinate congruence in the literal decoder is the ordinary signed
integer hit at the exact positive CRT progression, including arbitrary j. -/
theorem literal_parent_hit (p q s b r : ℕ) (A : ℕ→ℕ)
    (hr : r.Prime) (hcop : (p*q).Coprime r) (j : ℕ) :
    (r:ℤ)∣((↑(b+q*s):ℤ)+↑(p*q)*(j:ℤ))-(A r:ℤ) ↔
      (r:ℤ)∣(j:ℤ)-↑((literalLabel p q s (b:ℤ) (fun t=>(A t:ℤ)) r).val) := by
  let _ : NeZero r := ⟨hr.ne_zero⟩
  let L := literalLabel p q s (b:ℤ) (fun t=>(A t:ℤ)) r
  have he : ((↑(b+q*s):ℤ)+↑(p*q)*(j:ℤ))=↑(b+q*s+p*q*j) := by push_cast; ring
  rw [he,signed_nat_hit,signed_nat_hit]
  have hlabel := literal_label_eq p q s r (b:ℤ) (fun t=>(A t:ℤ)) (j:ℤ) hcop
  have he' : ((b:ℤ)+(q:ℤ)*((s:ℤ)+(p:ℤ)*(j:ℤ)))=↑(b+q*s+p*q*j) := by push_cast;ring
  rw [he',Int.cast_natCast,Int.cast_natCast,Int.cast_natCast] at hlabel
  change (b+q*s+p*q*j)≡A r [MOD r] ↔ j≡L.val [MOD r]
  calc
    _ ↔ ((b+q*s+p*q*j:ℕ):ZMod r)=(A r:ZMod r) := (ZMod.natCast_eq_natCast_iff _ _ _).symm
    _ ↔ (j:ZMod r)=L := hlabel.symm
    _ ↔ (j:ZMod r)=(L.val:ZMod r) := by rw [ZMod.natCast_zmod_val]
    _ ↔ _ := ZMod.natCast_eq_natCast_iff _ _ _

/-- Exact source (1950) start and coordinate sieve, using the actual
cofactorHit, parentSlope and literal forbidden-label map, not existential
choices of residues. -/
theorem actual_literal_parent (Y : ℕ) (S : Finset ℕ) (p : ℕ) (A : ℕ→ℕ) (U : ℝ)
    (hS : ∀t∈ S,t.Prime ∧ U<(t:ℝ)) (hp : p.Prime) (hpu : U<(p:ℝ)) (hnot : p∉ S) :
    let q := ∏t∈ S,t
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let hqp := cofactor_coprime_parent S p (fun t ht=>(hS t ht).1) hp hnot
    let b := cofactorHit q A
    let s := parentSlope p q hqp (A p) b
    let first := b+q*s
    let P := Nat.primesLE ⌊U⌋₊
    let Ain := fun r=>(literalLabel p q s (b:ℤ) (fun t=>(A t:ℤ)) r).val
    0 < b ∧ b ≤ q ∧ s < p ∧ 0 < first ∧ first ≤ p*q ∧
      (∀t∈ P,(p*q).Coprime t) ∧
      (∀t∈ P,∀j:ℕ,(t:ℤ)∣((first:ℤ)+↑(p*q)*(j:ℤ))-(A t:ℤ) ↔
        (t:ℤ)∣(j:ℤ)-(Ain t:ℤ)) ∧
      base Y (insert p S) P (fun t=>(A t:ℤ))=
        ((avoidInterval 0 (indexCount Y first (p*q)) P (fun t=>(Ain t:ℤ))).card:ℝ) := by
  dsimp only
  let q:=∏t∈ S,t
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let hqp:=cofactor_coprime_parent S p (fun t ht=>(hS t ht).1) hp hnot
  let b:=cofactorHit q A
  let s:=parentSlope p q hqp (A p) b
  let first:=b+q*s
  let P:=Nat.primesLE ⌊U⌋₊
  let Ain:=fun r=>(literalLabel p q s (b:ℤ) (fun t=>(A t:ℤ)) r).val
  have hqsf : Squarefree q :=
    IntervalBoundingSieve.squarefree_primeSet_product S (fun t ht=>(hS t ht).1)
  have hq : 0< q := prod_pos (fun t ht=>(hS t ht).1.pos)
  have hpq : 0< p*q := Nat.mul_pos hp.pos hq
  have hb_spec := cofactorHit_spec q hqsf A
  have hb : 0< b := hb_spec.1
  have hbq : b≤ q := hb_spec.2.1
  have hs : s< p := parentSlope_lt p q hqp (A p) b
  have hf : 0< first := (parent_start_bounds p q hqp (A p) b hb hbq).1
  have hfp : first≤ p*q := (parent_start_bounds p q hqp (A p) b hb hbq).2
  have hbclass (n : ℕ) : (∀t∈ S,n≡A t [MOD t]) ↔ n≡b [MOD q] := by
    have hspec := (primeHitRepresentative_spec q hqsf A).2.2 n
    rw [show q.primeFactors=S from primeFactors_product S (fun t ht=>(hS t ht).1)] at hspec
    change (∀t∈ S,n≡A t [MOD t]) ↔ n≡cofactorHit q A [MOD q]
    rw [cofactorHit_eq q hqsf A]
    exact hspec
  have hproj : ∀n:ℕ,0< n→((∀t∈ insert p S,n≡A t [MOD t])↔
    ∃j:ℕ,n=first+p*q*j) := by
    intro n hn
    rw [Finset.forall_mem_insert, hbclass n, parent_hit_iff p q hqp (A p) b n]
    exact positive_progression hpq hf hfp hn
  have hsel : ∀t∈ insert p S,t.Prime ∧ U<(t:ℝ) := by
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact ⟨hp,hpu⟩
    · exact hS t ht
  have hprod : p*q=∏t∈ insert p S,t := by rw [prod_insert hnot]
  have hsf : Squarefree (p*q) := by
    rw [hprod]
    exact IntervalBoundingSieve.squarefree_primeSet_product _ (fun t ht=>(hsel t ht).1)
  have hlarge : ∀t∈(p*q).primeFactors,U<(t:ℝ) := by
    rw [hprod,primeFactors_product (insert p S) (fun t ht=>(hsel t ht).1)]
    exact fun t ht=>(hsel t ht).2
  have hP : ∀t∈ P,t.Prime := fun t ht=>(Nat.mem_primesLE.mp ht).2
  have hcop : ∀t∈ P,(p*q).Coprime t := by
    intro t ht
    exact large_modulus_coprime_small U (p*q) hsf hlarge t (hP t ht)
      ((Nat.le_floor_iff' (hP t ht).ne_zero).mp (Nat.mem_primesLE.mp ht).1)
  have haff (t : ℕ) (ht : t∈ P) (j : ℕ) :
      (t:ℤ)∣((first:ℤ)+↑(p*q)*(j:ℤ))-(A t:ℤ) ↔
        (t:ℤ)∣(j:ℤ)-(Ain t:ℤ) :=
    literal_parent_hit p q s b t A (hP t ht) (hcop t ht) j
  exact ⟨hb,hbq,hs,hf,hfp,hcop,haff,
    actual_count_eq_coordinates Y first (p*q) (insert p S) P A Ain hpq hf hproj haff⟩

end
end DotJac20261227.DayLiteralParent1951
