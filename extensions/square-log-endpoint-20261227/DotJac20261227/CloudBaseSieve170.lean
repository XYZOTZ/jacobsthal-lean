import DotJac20261227.DayOuter1893
import DotJac20261227.DayRoot170
import OAI.NumberTheory.Jacobsthal.Sieve.ResidueCountDifference

open Finset Real JacobsthalQueue.FinalBridge226 JacobsthalQueue.ExactOuterTree
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open ErdosModulusRelative ErdosInverseCounts ErdosInverseHits
open DotJac20261227.DayOuter1893
open scoped BigOperators

namespace DotJac20261227.CloudBaseSieve170
noncomputable section

/-- The reduction of the signed residue a p to [0,p) is exact. -/
def residue (a : ℕ→ℤ) (p : ℕ) : ℕ := (a p % (p:ℤ)).toNat

theorem signed_hit_iff (a : ℕ→ℤ) (p n : ℕ) (hp : p.Prime) :
    (p:ℤ)∣(n:ℤ)-a p ↔ n%p=residue a p%p := by
  have hpz : (0:ℤ)<p := by exact_mod_cast hp.pos
  have hrep : (residue a p:ℤ)=a p%(p:ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpz.ne')
  have ha : Int.ModEq (p:ℤ) (a p) (residue a p:ℤ) := by
    unfold Int.ModEq
    rw [hrep,Int.emod_emod]
  change (p:ℤ)∣(n:ℤ)-a p ↔ Nat.ModEq p n (residue a p)
  rw [←Int.modEq_iff_dvd,←Int.natCast_modEq_iff]
  exact ⟨fun h=>h.symm.trans ha,fun h=>ha.trans h.symm⟩

theorem cutoff_eq_primesLE (z:ℕ) : LargePrimeDeletion.cutoffPrimes z=z.primesLE := by
  ext p
  simp only [LargePrimeDeletion.mem_cutoffPrimes,Nat.mem_primesLE]
  tauto

theorem euler_eq_V (u:ℝ) : SmallSieveFinite.smallEuler ⌊u⌋₊=V u := by
  unfold SmallSieveFinite.smallEuler V
  rw [cutoff_eq_primesLE]
  simp only [one_div]

theorem V_positive (u:ℝ) : 0<V u := by
  unfold V
  apply Finset.prod_pos
  intro p hp
  have hprime := (Nat.mem_primesLE.mp hp).2
  have hp1 : (1:ℝ)<p := by exact_mod_cast hprime.one_lt
  exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ)<p)).mpr hp1)

/-- The outer proof's signed integer A_d counts precisely the same set as
the pinned full squarefree CRT integer count. This proves equality, not
a comparison to a slightly larger progression nor an abstract row oracle. -/
theorem base_eq_modulusCount (Y : ℕ) (sel low : Finset ℕ) (a : ℕ→ℤ)
    (hs : ∀ p∈sel,p.Prime) (hl : ∀ p∈low,p.Prime) :
    base Y sel low a = (modulusCount Y low (residue a) (∏ p∈sel,p):ℝ) := by
  let d := ∏ p∈sel,p
  let emb : ℕ ↪ ℤ := ⟨Int.ofNat,fun _ _ h=>Int.ofNat_inj.mp h⟩
  have hset : (modulusCandidates Y low (residue a) d).map emb=actualBase Y sel low a := by
    ext n
    constructor
    · intro h
      obtain ⟨m,hm,rfl⟩:=mem_map.mp h
      obtain ⟨hm1,hmY,hmhit,hmavoid⟩:=
        (mem_modulusCandidates Y low (residue a) d m).mp hm
      rw [show d.primeFactors=sel from primeFactors_product sel hs] at hmhit
      apply Finset.mem_filter.mpr
      exact ⟨mem_Icc.mpr ⟨by change (1:ℤ)≤(m:ℤ);exact_mod_cast hm1,by change (m:ℤ)≤(Y:ℤ);exact_mod_cast hmY⟩,
        fun p hp=>(signed_hit_iff a p m (hs p hp)).mpr (hmhit p hp),
        fun p hp=>(not_congr (signed_hit_iff a p m (hl p hp))).mpr (hmavoid p hp)⟩
    · intro hn
      obtain ⟨hi,hhit,havoid⟩:=Finset.mem_filter.mp hn
      have hI := Finset.mem_Icc.mp hi
      have hn0 : 0≤n := by linarith [hI.1]
      have hcast : (n.toNat:ℤ)=n := Int.toNat_of_nonneg hn0
      apply mem_map.mpr
      refine ⟨n.toNat,?_,hcast⟩
      apply (mem_modulusCandidates Y low (residue a) d n.toNat).mpr
      rw [show d.primeFactors=sel from primeFactors_product sel hs]
      refine ⟨?_,?_,?_,?_⟩
      · exact_mod_cast (show (1:ℤ)≤(n.toNat:ℤ) by rw [hcast];exact hI.1)
      · exact_mod_cast (show (n.toNat:ℤ)≤Y by rw [hcast];exact hI.2)
      · intro p hp
        apply (signed_hit_iff a p n.toNat (hs p hp)).mp
        rw [hcast]
        exact hhit p hp
      · intro p hp
        apply (not_congr (signed_hit_iff a p n.toNat (hl p hp))).mp
        rw [hcast]
        exact havoid p hp
  unfold base modulusCount
  rw [Int.cast_natCast,←hset,Finset.card_map]

/-- Source (1894), stated at the true selected-set product and true cutoff,
with the uniform constant from the pinned indefinite-residue sieve. -/
theorem upper_actual_base :
    ∃ C u₀:ℝ,0<C ∧ 2≤u₀ ∧ ∀ u:ℝ,u₀≤u→∀ (Y:ℕ) (sel:Finset ℕ) (a:ℕ→ℤ),
    let d : ℕ := ∏ p∈sel,p
    let J : ℝ := (Y:ℝ)/d
    0<Y → (∀ p∈sel,p.Prime ∧ u<(p:ℝ)) → (9/10:ℝ)≤Real.log J/Real.log u →
    base Y sel (Nat.primesLE ⌊u⌋₊) a≤C*J*V u := by
  obtain ⟨C,hC,u₀,hu₀,hupper⟩ := SmallSieveUpper.progression_small_upper (9/10) (by norm_num)
  refine ⟨C,u₀,hC,hu₀,?_⟩
  intro u hu Y sel a
  dsimp only
  intro hY hsel hratio
  have hs (p : ℕ) (hp : p∈sel) := (hsel p hp).1
  let d : ℕ := ∏ p∈sel,p
  have hd : Squarefree d := IntervalBoundingSieve.squarefree_primeSet_product sel hs
  have hlarge (p:ℕ) (hp:p∈d.primeFactors) : u<(p:ℝ) := by
    rw [show d.primeFactors=sel from primeFactors_product sel hs] at hp
    exact (hsel p hp).2
  have hu2 : 2≤u := hu₀.trans hu
  have hu1 : 1<u := by linarith
  have hd0 : 0<d := Nat.pos_of_ne_zero hd.ne_zero
  have hJ : 0<(Y:ℝ)/(d:ℝ) := by positivity
  have hJL : u^(9/10:ℝ)≤(Y:ℝ)/(d:ℝ) := by
    calc
      _≤u^(Real.log ((Y:ℝ)/(d:ℝ))/Real.log u):=
        Real.rpow_le_rpow_of_exponent_le hu1.le hratio
      _=_:=SmallSieveRelative.rpow_log_ratio u _ hu1 hJ
  have hb := primeHitRepresentative_spec d hd (residue a)
  have hN := hitLength_error Y d (primeHitRepresentative d hd (residue a)) hd0 hb.1 hb.2.1
  have hh := hupper (hitLength Y d (primeHitRepresentative d hd (residue a))) u ((Y:ℝ)/(d:ℝ))
    (primeHitRepresentative d hd (residue a):ℤ) d (residue a) hu hJL hN
    (large_modulus_coprime_small u d hd hlarge)
  rw [base_eq_modulusCount Y sel _ a hs (fun p hp=>(Nat.mem_primesLE.mp hp).2),
    ←cutoff_eq_primesLE,←euler_eq_V,modulus_count_eq_offsets Y _ (residue a) d hd,
    offsets_eq_progression,Int.cast_natCast]
  exact hh

/-- Literal high-ratio CRT sieve, with the strong exponential remainder.
No linear sieve approximation or source threshold is assumed here. -/
theorem relative_actual_base (Y:ℕ) (sel:Finset ℕ) (a:ℕ→ℤ) (u:ℝ)
    (hu:2≤u) (hY:0<Y) (hsel:∀ p∈sel,p.Prime ∧ u<(p:ℝ)) :
    let d : ℕ := ∏ p∈sel,p
    let J : ℝ := (Y:ℝ)/d
    960048≤Real.log J/Real.log u →
    |base Y sel (Nat.primesLE ⌊u⌋₊) a/(J*V u)-1|≤
      3*Real.exp (-(Real.log J/Real.log u)/192) := by
  dsimp only
  intro hratio
  have hs (p : ℕ) (hp : p∈sel) := (hsel p hp).1
  let d : ℕ := ∏ p∈sel,p
  have hd : Squarefree d := IntervalBoundingSieve.squarefree_primeSet_product sel hs
  have hlarge (p:ℕ) (hp:p∈d.primeFactors) : u<(p:ℝ) := by
    rw [show d.primeFactors=sel from primeFactors_product sel hs] at hp
    exact (hsel p hp).2
  have hh := modulus_small_relative u Y d (residue a) hu hY hd hlarge hratio
  rw [base_eq_modulusCount Y sel _ a hs (fun p hp=>(Nat.mem_primesLE.mp hp).2),
    ←cutoff_eq_primesLE,←euler_eq_V]
  exact hh

#print axioms residue
#print axioms signed_hit_iff
#print axioms cutoff_eq_primesLE
#print axioms euler_eq_V
#print axioms V_positive
#print axioms base_eq_modulusCount
#print axioms upper_actual_base
#print axioms relative_actual_base

end
end DotJac20261227.CloudBaseSieve170
