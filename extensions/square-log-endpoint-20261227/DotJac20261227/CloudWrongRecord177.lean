import DotJac20261227.CloudRecordProbability177

open Finset Real Filter
open scoped BigOperators Topology
namespace DotJac20261227.CloudWrongRecord177
open DotJac20261227.CloudRecordProbability177 DotJac20261227.MorningStopTrace177
noncomputable section
open Classical
set_option maxHeartbeats 1500000

/-- All selected primes in a cell that agree with an admissible table
fraction and a distinct stored record. The stored record need not itself
be in the candidate table. -/
def wrongCell (B:Finset ℕ) (A:ℕ→ℤ) (T:Finset Fraction) (g:Fraction):Finset ℕ:=
  B.filter (fun p=>∃ f∈T,f≠g ∧ agrees A f p ∧ agrees A g p)

theorem wrongCell_mass (B:Finset ℕ) (A:ℕ→ℤ) (T:Finset Fraction) (g:Fraction)
    {η:ℝ} (hη:0≤η)
    (hpair:∀ f∈T,f≠g → pmass (conformBoth B A f g)≤η*pmass B) :
    pmass (wrongCell B A T g)≤(T.card:ℝ)*η*pmass B := by
  let C:=fun f=>if f=g then ∅ else conformBoth B A f g
  have hEq (f:Fraction):pmass (C f)=∑ p∈B,
      if f≠g ∧ agrees A f p ∧ agrees A g p then 1/(p:ℝ) else 0:=by
    by_cases h:f=g
    · simp [C,h,pmass]
    · simp [C,h,pmass,conformBoth,sum_filter]
  have hU:pmass (wrongCell B A T g)≤∑ f∈T,pmass (C f):=by
    simp_rw [hEq]
    unfold pmass wrongCell
    rw [sum_filter,sum_comm]
    apply sum_le_sum
    intro p hp
    by_cases h:∃ f∈T,f≠g ∧ agrees A f p ∧ agrees A g p
    · rw [ite_eq_left h]
      obtain ⟨f,hf,hfg,haf,hag⟩:=h
      have hh:=single_le_sum (s:=T)
        (f:=fun f=>if f≠g ∧ agrees A f p ∧ agrees A g p then 1/(p:ℝ) else 0)
        (fun _ _=>by positivity) hf
      rwa [ite_eq_left ⟨hfg,haf,hag⟩] at hh
    · rw [ite_eq_right h]
      exact sum_nonneg fun _ _=>by positivity
  calc
    _≤_:=hU
    _≤∑ f∈T,η*pmass B:=by
      apply sum_le_sum
      intro f hf
      by_cases h:f=g
      · simpa only [C,ite_eq_left h,pmass,sum_empty] using mul_nonneg hη (pmass_nonneg B)
      · simpa only [C,ite_eq_right h] using hpair f hf h
    _=_:=by simp;ring

/-- An actual one-coordinate restriction of the finite prime box pays
exactly its own reciprocal weight fraction, not a sum over anticipated
future choices or a condition on reaching the terminal radius. -/
theorem box_coordinate (n:ℕ) (B:Fin n→Finset ℕ) (j:Fin n) (C:Finset ℕ)
    (hCB:C⊆B j) {ε:ℝ} (_hε:0≤ε) (hC:pmass C≤ε*pmass (B j)) :
    (∑ f∈(Fintype.piFinset B).filter (fun f=>f j∈C),tupleWeight f)≤
      ε*(∏ i,pmass (B i)) := by
  let D:=fun i=>if i=j then C else B i
  have hSet:(Fintype.piFinset B).filter (fun f=>f j∈C)=Fintype.piFinset D:=by
    ext f
    simp only [mem_filter,Fintype.mem_piFinset]
    constructor
    · rintro ⟨hB,hC⟩ i
      by_cases h:i=j
      · subst i
        simpa [D] using hC
      · simpa [D,h] using hB i
    · intro hD
      refine ⟨?_,?_⟩
      · intro i
        by_cases h:i=j
        · subst i
          exact hCB (by simpa [D] using hD j)
        · simpa [D,h] using hD i
      · simpa [D] using hD j
  rw [hSet,box_mass D]
  let W:=∏ i∈(univ:Finset (Fin n)).erase j,pmass (B i)
  have hW:0≤W:=prod_nonneg fun i _=>pmass_nonneg _
  have hprod:(∏ i,pmass (D i))=W*pmass C:=by
    rw [←Finset.prod_erase_mul _ _ (mem_univ j)]
    congr 1
    · apply prod_congr rfl
      intro i hi
      simp [D,(mem_erase.mp hi).1]
    · simp [D]
  have hFull:(∏ i,pmass (B i))=W*pmass (B j):=(Finset.prod_erase_mul _ _ (mem_univ j)).symm
  rw [hprod,hFull]
  calc
    _≤W*(ε*pmass (B j)):=mul_le_mul_of_nonneg_left hC hW
    _=_:=by ring

/-- The union of coordinate restrictions in a finite independent box
is bounded by n times the uniform coordinate bound. -/
theorem box_wrong_union {n:ℕ} (B C:Fin n→Finset ℕ)
    (hCB:∀ j,C j⊆B j) {ε:ℝ} (hε:0≤ε)
    (hC:∀ j,pmass (C j)≤ε*pmass (B j)) :
    (∑ f∈(Fintype.piFinset B).filter (fun f=>∃ j,f j∈C j),tupleWeight f)≤
      (n:ℝ)*ε*(∏ i,pmass (B i)) := by
  let H:=Fintype.piFinset B
  let T:=fun j=>H.filter (fun f=>f j∈C j)
  have hU:(∑ f∈H.filter (fun f=>∃ j,f j∈C j),tupleWeight f)≤
      ∑ j:Fin n,∑ f∈T j,tupleWeight f:=by
    simp_rw [T,sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro f hf
    by_cases h:∃ j,f j∈C j
    · rw [ite_eq_left h]
      obtain ⟨j,hj⟩:=h
      have hh:=single_le_sum (s:=(univ:Finset (Fin n)))
        (f:=fun i=>if f i∈C i then tupleWeight f else 0)
        (fun i _=>by split <;> first | exact tupleWeight_nonneg f | norm_num) (mem_univ j)
      rwa [ite_eq_left hj] at hh
    · rw [ite_eq_right h]
      exact sum_nonneg fun j _=>by split <;> first | exact tupleWeight_nonneg f | norm_num
  calc
    _≤_:=hU
    _≤∑ j:Fin n,ε*(∏ i,pmass (B i)):=by
      apply sum_le_sum
      intro j _
      exact box_coordinate n B j (C j) (hCB j) hε (hC j)
    _=_:=by simp;ring

/-- Full finite bound for the earlier-wrong-record exception in §177.4.
There is a single stored record in each cell. Any earlier corrupt
record must be one of these overlap events, so this bound controls
it without conditioning on the future. -/
theorem earlier_wrong_record_bound {n:ℕ} (B:Fin n→Finset ℕ)
    (A:ℕ→ℤ) (T:Finset Fraction) (records:Fin n→Option Fraction)
    {η:ℝ} (hη:0≤η) (hpair:∀ j g,records j=some g → ∀ f∈T,f≠g →
      pmass (conformBoth (B j) A f g)≤η*pmass (B j)) :
    let C:=fun j=>match records j with | none=>∅ | some g=>wrongCell (B j) A T g
    (∑ f∈(Fintype.piFinset B).filter (fun f=>∃ j,f j∈C j),tupleWeight f)≤
      (n:ℝ)*(T.card:ℝ)*η*(∏ i,pmass (B i)) := by
  dsimp only
  let C:=fun j=>match records j with | none=>∅ | some g=>wrongCell (B j) A T g
  have hCB (j:Fin n):C j⊆B j:=by
    cases h:records j
    · simp [C,h]
    · simp only [C,h,wrongCell]
      exact filter_subset _ _
  have hC (j:Fin n):pmass (C j)≤((T.card:ℝ)*η)*pmass (B j):=by
    cases h:records j with
    | none =>
      simpa only [C,h,pmass,sum_empty] using mul_nonneg (mul_nonneg (Nat.cast_nonneg T.card) hη) (pmass_nonneg (B j))
    | some g =>
      simpa only [C,h,←mul_assoc] using wrongCell_mass (B j) A T g hη (hpair j g h)
  have h:=box_wrong_union B C hCB (mul_nonneg (Nat.cast_nonneg T.card) hη) hC
  simpa only [mul_assoc] using h

/-- The geometric failure factor is a genuine polynomial power in w,
uniformly for any integer number of large cells above c log w−1. -/
theorem geometric_to_power {w c ρ:ℝ} {n:ℕ} (hw:0<w) (hρ:0<ρ) (hρ1:ρ<1)
    (hn:c*log w-1≤(n:ℝ)) :
    ρ^n≤ρ⁻¹*w^(c*log ρ) := by
  calc
    ρ^n=ρ^(n:ℝ):=(rpow_natCast _ _).symm
    _≤ρ^(c*log w-1):=rpow_le_rpow_of_exponent_ge hρ hρ1.le hn
    _=ρ⁻¹*w^(c*log ρ):=by
      rw [rpow_sub hρ,rpow_one,rpow_def_of_pos hρ,rpow_def_of_pos hw]
      rw [show log ρ*(c*log w)=log w*(c*log ρ) by ring]
      ring

#print axioms wrongCell_mass
#print axioms box_coordinate
#print axioms box_wrong_union
#print axioms earlier_wrong_record_bound
#print axioms geometric_to_power
end
end DotJac20261227.CloudWrongRecord177
