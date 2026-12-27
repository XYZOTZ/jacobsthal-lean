import DotJac20261227.DayCommonGeometry1951
import OAI.NumberTheory.Jacobsthal.Sieve.ResidueCountDifference

open Real Finset JacobsthalQueue.ExactOuterTree JacobsthalQueue.FinalBridge226
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open scoped BigOperators
namespace DotJac20261227.DayCommonActual1951
open DotJac20261227.DayCommonJ1951 DotJac20261227.Eq1950SharedCRT
open DotJac20261227.DayOuter1893 DotJac20261227.CloudBaseSieve170
open ProgressionSmallSieve ErdosInverseHits ErdosInverseCounts ErdosModulusRelative
noncomputable section
open Classical

theorem signed_nat_hit (p n c : ℕ) :
    (p:ℤ)∣(n:ℤ)-(c:ℤ) ↔ n≡c [MOD p] := by
  rw [←Int.modEq_iff_dvd,Int.natCast_modEq_iff]
  exact ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩

/-- Actual affine change of residues, uniform in the coordinate j. -/
theorem coordinate_classes (P : Finset ℕ) (first pq : ℕ) (A : ℕ→ℕ)
    (hP : ∀t∈P,t.Prime) (hcop : ∀t∈P,pq.Coprime t) :
    ∃ Ain : ℕ→ℕ,∀t∈P,∀j : ℕ,
      (t:ℤ)∣((first:ℤ)+(pq:ℤ)*j)-(A t:ℤ) ↔
        (t:ℤ)∣(j:ℤ)-(Ain t:ℤ) := by
  have hchoice : ∀ t : ℕ,∃ b:ℕ,t∈P→∀j:ℕ,
      (t:ℤ)∣((first:ℤ)+(pq:ℤ)*j)-(A t:ℤ) ↔
        (t:ℤ)∣(j:ℤ)-(b:ℤ) := by
    intro t
    by_cases ht:t∈P
    · obtain ⟨b,hb⟩:=exists_integer_affine_residue (first:ℤ) pq (A t)
        (hP t ht) (hcop t ht)
      refine ⟨b,fun _ j=>?_⟩
      rw [signed_nat_hit]
      rw [←Int.modEq_iff_dvd]
      exact ⟨fun h=>(hb j).mp h.symm,fun h=>((hb j).mpr h).symm⟩
    · exact ⟨0,fun ht' _=>False.elim (ht ht')⟩
  choose Ain hAin using hchoice
  exact ⟨Ain,hAin⟩

/-- Genuine positive integer count at Y equals its affine coordinate
survivor count, with exact [0,indexCount) interval. -/
theorem actual_count_eq_coordinates (Y first pq : ℕ) (sel P : Finset ℕ)
    (A Ain : ℕ→ℕ) (hpq : 0<pq) (hf : 0<first)
    (hproj : ∀n:ℕ,0<n→((∀t∈sel,n≡A t [MOD t])↔
      ∃j:ℕ,n=first+pq*j))
    (haff : ∀t∈P,∀j:ℕ,(t:ℤ)∣((first:ℤ)+(pq:ℤ)*j)-(A t:ℤ) ↔
      (t:ℤ)∣(j:ℤ)-(Ain t:ℤ)) :
    base Y sel P (fun p=>(A p:ℤ))=
      ((avoidInterval 0 (indexCount Y first pq) P (fun p=>(Ain p:ℤ))).card:ℝ) := by
  let L:=indexCount Y first pq
  let e : ℤ ↪ ℤ := ⟨fun x=>(first:ℤ)+(pq:ℤ)*x,by
    intro x y he
    have hq:(pq:ℤ)≠0:=by exact_mod_cast hpq.ne'
    exact mul_left_cancel₀ hq (add_left_cancel he)⟩
  have hmap : (avoidInterval 0 L P (fun p=>(Ain p:ℤ))).map e =
      actualBase Y sel P (fun p=>(A p:ℤ)) := by
    ext n
    constructor
    · intro hn
      obtain ⟨j,hj,rfl⟩:=mem_map.mp hn
      obtain ⟨hI,hav⟩:=mem_filter.mp hj
      obtain ⟨hj0,hjhi⟩:=mem_Ico.mp hI
      have hj0':0≤j:=by simpa using hj0
      let k:=j.toNat
      have hk:(k:ℤ)=j:=Int.toNat_of_nonneg hj0'
      have hkL:k<L:=by
        exact_mod_cast (show (k:ℤ)<(L:ℤ) by rw [hk];simpa using hjhi)
      have hnY:= (index_mem_iff hpq).mp hkL
      have hn0:0<first+pq*k:=Nat.add_pos_left hf _
      have hhit:∀t∈sel,(first+pq*k)≡A t [MOD t]:=
        (hproj (first+pq*k) hn0).mpr ⟨k,rfl⟩
      have he : e j=(↑(first+pq*k):ℤ) := by
        change (first:ℤ)+(pq:ℤ)*j=_
        rw [←hk,Nat.cast_add,Nat.cast_mul]
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨?_,?_⟩,?_,?_⟩
      · rw [he];exact_mod_cast hn0
      · rw [he];exact_mod_cast hnY
      · intro t ht
        change (t:ℤ)∣e j-(A t:ℤ)
        rw [he,signed_nat_hit]
        exact hhit t ht
      · intro t ht
        change ¬(t:ℤ)∣(first:ℤ)+(pq:ℤ)*j-(A t:ℤ)
        rw [←hk]
        intro hh
        have hhit := (haff t ht k).mp hh
        apply hav t ht
        simpa only [hk] using hhit
    · intro hn
      obtain ⟨hi,hhit,hav⟩:=mem_filter.mp hn
      obtain ⟨hn1,hnY⟩:=mem_Icc.mp hi
      let m:=n.toNat
      have hm:(m:ℤ)=n:=Int.toNat_of_nonneg (by omega)
      have hmpos : (0:ℤ)<(m:ℤ) := by rw [hm];omega
      have hm0 : 0 < m := by exact_mod_cast hmpos
      have hmY:m≤Y:=by exact_mod_cast (show (m:ℤ)≤Y by rwa [hm])
      have hhit' : ∀t∈sel,m≡A t [MOD t]:=by
        intro t ht
        apply (signed_nat_hit t m (A t)).mp
        rw [hm]
        exact hhit t ht
      obtain ⟨k,hk⟩:=(hproj m hm0).mp hhit'
      have hkL:k<L:=(index_mem_iff hpq).mpr (hk ▸ hmY)
      have hnEq : n=(first:ℤ)+(pq:ℤ)*k := by
        rw [←hm,hk,Nat.cast_add,Nat.cast_mul]
      apply mem_map.mpr
      refine ⟨(k:ℤ),mem_filter.mpr ⟨mem_Ico.mpr ⟨by positivity,?_⟩,?_⟩,?_⟩
      · simpa only [Nat.cast_zero,zero_add] using (show (k:ℤ)<(L:ℤ) by exact_mod_cast hkL)
      · intro t ht
        exact fun hh=>hav t ht (by rw [hnEq];exact (haff t ht k).mpr hh)
      · change (first:ℤ)+(pq:ℤ)*k=n
        exact hnEq.symm
  unfold base
  rw [←hmap,card_map]

/-- True selected factors and true small sieve cutoff, no postulated
cofactor coprimality or count equality. This returns the literal first
positive CRT element and coordinate classes for all primes ≤U. -/
theorem actual_shared_coordinates (Y : ℕ) (S:Finset ℕ) (p:ℕ) (A:ℕ→ℕ) (U:ℝ)
    (hS : ∀t∈S,t.Prime ∧ U<(t:ℝ)) (hp:p.Prime) (hpu:U<(p:ℝ)) (hnot:p∉S) :
    let q := ∏ t∈S,t
    let pq := p*q
    let P := Nat.primesLE ⌊U⌋₊
    ∃ b s first:ℕ,∃ Ain:ℕ→ℕ,0<b ∧ b≤q ∧ s<p ∧ first=b+q*s ∧
      0<first ∧ first≤pq ∧
      (∀t∈P,∀j:ℕ,(t:ℤ)∣((first:ℤ)+(pq:ℤ)*j)-(A t:ℤ) ↔
        (t:ℤ)∣(j:ℤ)-(Ain t:ℤ)) ∧
      base Y (insert p S) P (fun t=>(A t:ℤ))=
        ((avoidInterval 0 (indexCount Y first pq) P (fun t=>(Ain t:ℤ))).card:ℝ) := by
  dsimp only
  let q:=∏t∈S,t
  let pq:=p*q
  let P:=Nat.primesLE ⌊U⌋₊
  obtain ⟨b,s,first,hb,hbq,hs,hfirst,hf,hfp,_hbc,_hfirstp,hproj⟩:=
    actual_pq_progression S A (fun t ht=>(hS t ht).1) hp hnot
  have hq:0<q:=prod_pos (fun t ht=>(hS t ht).1.pos)
  have hpq:0<pq:=Nat.mul_pos hp.pos hq
  have hsel : ∀t∈insert p S,t.Prime ∧ U<(t:ℝ) := by
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact ⟨hp,hpu⟩
    · exact hS t ht
  have he : pq=∏t∈insert p S,t := by
    rw [prod_insert hnot]
  have hsf : Squarefree pq := by
    rw [he]
    exact IntervalBoundingSieve.squarefree_primeSet_product _ (fun t ht=>(hsel t ht).1)
  have hlarge : ∀t∈pq.primeFactors,U<(t:ℝ) := by
    rw [he,primeFactors_product (insert p S) (fun t ht=>(hsel t ht).1)]
    exact fun t ht=>(hsel t ht).2
  have hP:∀t∈P,t.Prime:=fun t ht=>(Nat.mem_primesLE.mp ht).2
  have hcop:∀t∈P,pq.Coprime t:=by
    intro t ht
    exact large_modulus_coprime_small U pq hsf hlarge t (hP t ht)
      ((Nat.le_floor_iff' (hP t ht).ne_zero).mp (Nat.mem_primesLE.mp ht).1)
  obtain ⟨Ain,hain⟩:=coordinate_classes P first pq A hP hcop
  have hproj' : ∀n:ℕ,0<n→((∀t∈insert p S,n≡A t [MOD t])↔
    ∃j:ℕ,n=first+pq*j):=by
    intro n hn
    rw [hproj n hn]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨j,by rw [hj,hfirst];dsimp [pq];ring⟩
    · rintro ⟨j,hj⟩
      exact ⟨j,by rw [hj,hfirst];dsimp [pq];ring⟩
  exact ⟨b,s,first,Ain,hb,hbq,hs,hfirst,hf,hfp,hain,
    actual_count_eq_coordinates Y first pq (insert p S) P A Ain hpq hf hproj' hain⟩

#print axioms signed_nat_hit
#print axioms coordinate_classes
#print axioms actual_count_eq_coordinates
#print axioms actual_shared_coordinates
end
end DotJac20261227.DayCommonActual1951



