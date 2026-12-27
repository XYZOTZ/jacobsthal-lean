import DotJac20261227.Eq1946SelectedPrimeSplit
import DotJac20261227.Eq1962SparseLaw
import DotJac20261227.Eq1946SmallLiteralSource

/-! Exact large-height (1961) pattern and the original literal (1959)
forbidden-position event. The two aggregate target classes are constructed
from the *same actual prescribed residues*, independently of sampled p.
No distributional assumption is used in this arithmetic adapter. -/
namespace DotJac20261227.Eq1962LiteralLarge
open Finset
open OAI.Erdos970.ErdosVarianceSmallModel OAI.Erdos970.ErdosInversePrimeBin
open DotJac20261227.Eq1946SmallUnits DotJac20261227.Eq1946SmallLiteralSource
open DotJac20261227.Eq1946SmallClassApproxDraft DotJac20261227.Eq1946SelectedPrimeSplit
open DotJac20261227.Eq1962ActualSplit DotJac20261227.Eq1962SparsePattern
open DotJac20261227.Eq1962SparseAffine DotJac20261227.Eq1962SparseLaw
open DotJac20261227.Eq1946ActualRelative DotJac20261227.Eq1939SourceVariance
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 8000000

/-- The literal label solves the first actual affine congruence whenever
p and q are units modulo the tested prime. -/
theorem literal_affine0 (p q k t : ℕ) (b : ℤ) (a : ℕ→ℤ) (ht : t.Prime)
    (hcop : (p*q).Coprime t) :
    (k:ZMod t)+(p:ZMod t)*literalLabel p q k b a t=canonicalBeta0 q b a t := by
  let _ : NeZero t := ⟨ht.ne_zero⟩
  let j : ℤ := (literalLabel p q k b a t).val
  have hj : (j:ZMod t)=literalLabel p q k b a t := by
    dsimp [j]
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  have hhit := (literal_label_eq p q k t b a j hcop).mp hj
  push_cast at hhit
  rw [hj] at hhit
  have hEq : (q:ZMod t)*((k:ZMod t)+(p:ZMod t)*literalLabel p q k b a t) = (a t:ZMod t)-(b:ZMod t) := by
    linear_combination hhit
  have hq : q.Coprime t := hcop.of_dvd_left (dvd_mul_left q p)
  let u := natUnit q t
  have hi : (q:ZMod t)*(↑(u⁻¹):ZMod t)=1 := by rw [←natUnit_coe q t hq,show natUnit q t=u by rfl,Units.mul_inv]
  have hm := congrArg (fun z:ZMod t=>z*(↑(u⁻¹):ZMod t)) hEq
  rw [mul_right_comm,hi,one_mul] at hm
  unfold canonicalBeta0
  push_cast
  exact hm

/-- The second equation is exact after multiplication by the actual
rational denominator; no cancellation across an unproved nonunit. -/
theorem literal_affine1 (H q qA qE Ds p k t : ℕ) (C0 As b m : ℤ) (a : ℕ→ℤ)
    (ht : t.Prime) (hcop : (p*q).Coprime t)
    (hq : q=qA*qE) (hH : H=Ds*qE) (hC : C0*(qA:ℤ)=(Ds:ℤ)*b-As)
    (hpm : (p:ℤ)*m=C0+(H:ℤ)*(k:ℤ)) :
    (p:ZMod t)*(qA:ZMod t)*((m:ZMod t)+(H:ZMod t)*literalLabel p q k b a t)=canonicalBeta1 Ds As a t := by
  let _ : NeZero t := ⟨ht.ne_zero⟩
  let j : ℤ := (literalLabel p q k b a t).val
  have hj : (j:ZMod t)=literalLabel p q k b a t := by
    dsimp [j]
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  have hhit := (literal_label_eq p q k t b a j hcop).mp hj
  have hid := congrArg (fun n:ℤ=>(n:ZMod t)) (scaled_integer_identity H q qA qE Ds p k C0 As b m j hq hH hC hpm)
  push_cast at hhit hid
  rw [hhit,hj] at hid
  unfold canonicalBeta1
  push_cast
  exact hid.symm

variable {I : Type*} [Fintype I]

omit [Fintype I] in
theorem largePairwise (q : I→ℕ) (hqP : ∀i,(q i).Prime) (hq : Function.Injective q) :
    ∀i j,i≠j→(q i).Coprime (q j) :=
  fun i j hij=>(Nat.coprime_primes (hqP i) (hqP j)).mpr (fun he=>hij (hq he))

theorem largeCross (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : I→ℕ) (hqP : ∀i,(q i).Prime)
    (hc : Disjoint A ((univ : Finset I).image q)) : ∀t∈A,∀i,t.Coprime (q i) := by
  intro t ht i
  apply (Nat.coprime_primes (hA t ht) (hqP i)).mpr
  intro he
  exact (Finset.disjoint_left.mp hc ht) (he.symm ▸ mem_image_of_mem q (mem_univ i))

theorem index_test_prime (A : Finset ℕ) (q : I→ℕ) (i : Index A I) : rMod A q i∈testPrimes A q := by
  cases i with
  | inl t=>exact mem_union_left _ t.property
  | inr p=>exact mem_union_right _ (mem_image_of_mem q (mem_univ p))

/-- The actual source split bijection in sum-index form. -/
def splitting (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : I→ℕ) (hqP : ∀i,(q i).Prime)
    (hq : Function.Injective q) (hc : Disjoint A ((univ : Finset I).image q)) (H : ℕ) :
    (ZMod (sourceT0 A q H) × ZMod (sourceT1 A q H)) ≃ (∀i,Fin (rMod A q i)) :=
  splitCRT (rMod A q) (rMod_pos A hA q (fun i=>(hqP i).pos))
    (rMod_coprime A hA q (largePairwise q hqP hq) (largeCross A hA q hqP hc)) (actualSide A q H)

/-- Target CRT tuple of the literal prescribed residues; the T0 side
uses beta0, the T1 side beta1. This target does not depend on p. -/
def targetIndex (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : I→ℕ) (hqP : ∀i,(q i).Prime)
    (H qProd Ds : ℕ) (b As : ℤ) (a : ℕ→ℤ) (i : Index A I) : Fin (rMod A q i) :=
  let t := rMod A q i
  let _ : NeZero t := ⟨(rMod_pos A hA q (fun i=>(hqP i).pos) i).ne'⟩
  ⟨(if t∣H then canonicalBeta0 qProd b a t else canonicalBeta1 Ds As a t).val,ZMod.val_lt _⟩

def targetPair (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : I→ℕ) (hqP : ∀i,(q i).Prime)
    (hq : Function.Injective q) (hc : Disjoint A ((univ : Finset I).image q))
    (H qProd Ds : ℕ) (b As : ℤ) (a : ℕ→ℤ) : ZMod (sourceT0 A q H) × ZMod (sourceT1 A q H) :=
  (splitting A hA q hqP hq hc H).symm (targetIndex A hA q hqP H qProd Ds b As a)

/-- Canonical source reduction of the T0 side. -/
theorem split_projection0 (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : I→ℕ) (hqP : ∀i,(q i).Prime)
    (hq : Function.Injective q) (hc : Disjoint A ((univ : Finset I).image q)) (H : ℕ)
    [NeZero (sourceT0 A q H)] (i : Index A I) (hi : rMod A q i∣H)
    (x : ZMod (sourceT0 A q H) × ZMod (sourceT1 A q H)) :
    (((splitting A hA q hqP hq hc H x i).val:ℕ):ZMod (rMod A q i)) =
    ZMod.castHom (source_prime_dvd0 A q H (rMod A q i) hq hc (index_test_prime A q i) hi) (ZMod (rMod A q i)) x.1 := by
  unfold splitting
  rw [splitCRT_apply,ite_eq_left hi,castHom_eq_valmod]

theorem split_projection1 (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : I→ℕ) (hqP : ∀i,(q i).Prime)
    (hq : Function.Injective q) (hc : Disjoint A ((univ : Finset I).image q)) (H : ℕ)
    [NeZero (sourceT1 A q H)] (i : Index A I) (hi : ¬rMod A q i∣H)
    (x : ZMod (sourceT0 A q H) × ZMod (sourceT1 A q H)) :
    (((splitting A hA q hqP hq hc H x i).val:ℕ):ZMod (rMod A q i)) =
    ZMod.castHom (source_prime_dvd1 A q H (rMod A q i) hq hc (index_test_prime A q i) hi) (ZMod (rMod A q i)) x.2 := by
  unfold splitting
  rw [splitCRT_apply,ite_eq_right hi,castHom_eq_valmod]

/-- Aggregate target projection is exactly the actual beta0 at each
selected divisor test. -/
theorem target_projection0 (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : I→ℕ) (hqP : ∀i,(q i).Prime)
    (hq : Function.Injective q) (hc : Disjoint A ((univ : Finset I).image q))
    (H qProd Ds : ℕ) (b As : ℤ) (a : ℕ→ℤ) [NeZero (sourceT0 A q H)]
    (i : Index A I) (hi : rMod A q i∣H) :
    ZMod.castHom (source_prime_dvd0 A q H (rMod A q i) hq hc (index_test_prime A q i) hi) (ZMod (rMod A q i))
      (targetPair A hA q hqP hq hc H qProd Ds b As a).1=canonicalBeta0 qProd b a (rMod A q i) := by
  let _ : NeZero (rMod A q i) := ⟨(rMod_pos A hA q (fun i=>(hqP i).pos) i).ne'⟩
  rw [←split_projection0 A hA q hqP hq hc H i hi]
  unfold targetPair
  rw [Equiv.apply_symm_apply]
  simp [targetIndex,hi]

theorem target_projection1 (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : I→ℕ) (hqP : ∀i,(q i).Prime)
    (hq : Function.Injective q) (hc : Disjoint A ((univ : Finset I).image q))
    (H qProd Ds : ℕ) (b As : ℤ) (a : ℕ→ℤ) [NeZero (sourceT1 A q H)]
    (i : Index A I) (hi : ¬rMod A q i∣H) :
    ZMod.castHom (source_prime_dvd1 A q H (rMod A q i) hq hc (index_test_prime A q i) hi) (ZMod (rMod A q i))
      (targetPair A hA q hqP hq hc H qProd Ds b As a).2=canonicalBeta1 Ds As a (rMod A q i) := by
  let _ : NeZero (rMod A q i) := ⟨(rMod_pos A hA q (fun i=>(hqP i).pos) i).ne'⟩
  rw [←split_projection1 A hA q hqP hq hc H i hi]
  unfold targetPair
  rw [Equiv.apply_symm_apply]
  simp [targetIndex,hi]

/-- Exact aggregate solution to both affine congruences for given
actual prime unit classes and literal k0,m0. -/
def positionPair {T0 T1 : ℕ} (beta : ZMod T0) (delta : ZMod T1)
    (u0 : (ZMod T0)ˣ) (u1 qu uH : (ZMod T1)ˣ) (k : ℕ) (m : ℤ) : ZMod T0 × ZMod T1 :=
  ((↑(u0⁻¹):ZMod T0)*(beta-(k:ZMod T0)),
    (↑(uH⁻¹):ZMod T1)*((↑((u1*qu)⁻¹):ZMod T1)*delta-(m:ZMod T1)))

theorem position_equations {T0 T1 : ℕ} (beta : ZMod T0) (delta : ZMod T1)
    (u0 : (ZMod T0)ˣ) (u1 qu uH : (ZMod T1)ˣ) (k : ℕ) (m : ℤ) :
    (k:ZMod T0)+(u0:ZMod T0)*(positionPair beta delta u0 u1 qu uH k m).1=beta ∧
    (u1:ZMod T1)*(qu:ZMod T1)*((m:ZMod T1)+(uH:ZMod T1)*(positionPair beta delta u0 u1 qu uH k m).2)=delta := by
  constructor
  · simp only [positionPair,←mul_assoc,Units.mul_inv,one_mul]
    ring
  · simp only [positionPair,←mul_assoc,Units.mul_inv,one_mul]
    rw [show (m:ZMod T1)+((↑((u1*qu)⁻¹):ZMod T1)*delta-(m:ZMod T1))=
      (↑((u1*qu)⁻¹):ZMod T1)*delta by ring]
    rw [←Units.val_mul,←mul_assoc,Units.mul_inv,one_mul]

/-- Re-rendering this literal solution gives precisely pattern (1961),
with the two genuine k0/m0 congruences. -/
theorem render_position_pair {T0 T1 : ℕ} [NeZero T0] [NeZero T1]
    (beta : ZMod T0) (delta : ZMod T1) (u0 : (ZMod T0)ˣ) (u1 qu uH : (ZMod T1)ˣ)
    (k : ℕ) (m : ℤ) :
    render beta delta qu uH ((u0,u1),positionPair beta delta u0 u1 qu uH k m)=
      ((u0.val.val:ℤ),((k:ZMod T0).val:ℤ),(u1.val.val:ℤ),((m:ZMod T1).val:ℤ)) := by
  simp only [render,positionPair,←mul_assoc,Units.mul_inv,one_mul,sub_sub_cancel]

end
end DotJac20261227.Eq1962LiteralLarge
