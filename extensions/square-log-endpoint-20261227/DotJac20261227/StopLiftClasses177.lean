import DotJac20261227.StoppedCongruence177
import DotJac20261227.PrimeAPIntersection177

open Finset
open scoped BigOperators Classical
namespace DotJac20261227.StopLiftClasses177
open StoppedCongruence177
open PrimeAPIntersection177
noncomputable section

def radical (Q : ℕ) := ∏ t∈Q.primeFactors,t

def liftIndices (Q : ℕ) (n0 c : ℤ) (a : ℕ→ℤ) : Finset (Fin (radical Q)) :=
  univ.filter fun k ↦ ∀ t : ↥Q.primeFactors,
    ((n0+(k.val:ℤ)*c:ℤ):ZMod t.val)≠(a t.val:ZMod t.val)

/-- Canonical genuine integer classes modulo Q*rad(Q). -/
def allowedClasses (Q b : ℕ) (n0 c : ℤ) (a : ℕ→ℤ) : Finset ℕ :=
  (liftIndices Q n0 c a).image (fun k ↦ b+Q*k.val)

theorem base_unit_exists (Q : ℕ) [NeZero Q] (A c : ℤ)
    (hA : IsUnit (A:ZMod Q)) (hc : IsUnit (c:ZMod Q)) :
    ∃ b : ℕ, b<Q ∧ b.Coprime Q ∧ ∃ n0 : ℤ,(Q:ℤ)*n0=A+(b:ℤ)*c := by
  obtain ⟨u,hu⟩ := hc
  obtain ⟨v,hv⟩ := hA
  let x : (ZMod Q)ˣ := (-v)*u⁻¹
  let b : ℕ := (x:ZMod Q).val
  have hb : (b:ZMod Q)=(x:ZMod Q) := ZMod.natCast_zmod_val _
  have hbu : b.Coprime Q := (ZMod.isUnit_iff_coprime b Q).mp (hb ▸ x.isUnit)
  have he : ((A+(b:ℤ)*c:ℤ):ZMod Q)=0 := by
    rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,hb,←hu,←hv]
    simp [x,mul_assoc]
  obtain ⟨n0,hn0⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
  exact ⟨b,ZMod.val_lt _,hbu,n0,hn0.symm⟩

lemma radical_dvd (Q : ℕ) : radical Q∣Q := Nat.prod_primeFactors_dvd Q
lemma radical_pos (Q : ℕ) : 0<radical Q := prod_pos (fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).pos)
lemma prime_dvd_radical {Q t : ℕ} (ht : t∈Q.primeFactors) : t∣radical Q :=
  dvd_prod_of_mem (fun t : ℕ ↦ t) ht

lemma lift_injective {Q b : ℕ} (hQ : 0<Q) : Function.Injective (fun k : Fin (radical Q) ↦ b+Q*k.val) := by
  intro x y h
  apply Fin.ext
  exact Nat.eq_of_mul_eq_mul_left hQ (Nat.add_left_cancel h)

theorem allowedClasses_ratio {Q b : ℕ} (hQ : 0<Q) (n0 c : ℤ) (a : ℕ→ℤ)
    (hc : ∀ t∈Q.primeFactors,IsUnit (c:ZMod t)) :
    ((allowedClasses Q b n0 c a).card:ℝ)/((Q*radical Q).totient:ℝ)=1/(Q:ℝ) := by
  unfold allowedClasses
  rw [card_image_of_injective _ (lift_injective hQ)]
  exact actual_lift_ratio Q hQ n0 c a hc

theorem allowedClasses_unit {Q b : ℕ} {n0 c : ℤ} {a : ℕ→ℤ}
    (hb : b<Q) (hbu : b.Coprime Q) {r : ℕ} (hr : r∈allowedClasses Q b n0 c a) :
    r<Q*radical Q ∧ r.Coprime (Q*radical Q) := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hr
  have hmod : b+Q*k.val≡b [MOD Q] := by
    change (b+Q*k.val)%Q=b%Q
    simp [Nat.add_mod]
  have hc := coprime_congruent hmod hbu
  refine ⟨?_,hc.mul_right (hc.of_dvd_right (radical_dvd Q))⟩
  have hk' : k.val+1≤radical Q := k.isLt
  calc
    b+Q*k.val < Q+Q*k.val := Nat.add_lt_add_right hb _
    _ = Q*(k.val+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left Q hk'

/-- Every actual prime in an allowed canonical class produces an integral n
and avoids all prescribed original t|Q residues, by the true affine period.
The original interval membership will be imposed by (1966) bounds on m. -/
theorem allowed_class_actual_n {Q b p : ℕ} {n0 c A : ℤ} {a : ℕ→ℤ}
    (hbase : (Q:ℤ)*n0=A+(b:ℤ)*c) {r : ℕ} (hr : r∈allowedClasses Q b n0 c a)
    (hp : p≡r [MOD Q*radical Q]) :
    ∃ n : ℤ,(Q:ℤ)*n=A+(p:ℤ)*c ∧ ∀ t∈Q.primeFactors,
      (n:ZMod t)≠(a t:ZMod t) := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hr
  have hmod : (p:ℤ)≡(b+Q*k.val:ℕ) [ZMOD (Q*radical Q:ℕ)] := by exact_mod_cast hp
  have hdiv : ((Q*radical Q:ℕ):ℤ) ∣ (p:ℤ)-((b+Q*k.val:ℕ):ℤ) :=
    Int.modEq_iff_dvd.mp hmod.symm
  obtain ⟨j,hj⟩ := hdiv
  have he : (p:ℤ)=(b:ℤ)+(Q:ℤ)*((k.val:ℤ)+(radical Q:ℤ)*j) := by
    push_cast at hj
    linarith only [hj]
  refine ⟨n0+((k.val:ℤ)+(radical Q:ℤ)*j)*c,?_ ,?_⟩
  · rw [affine_lift hbase,he]
  · intro t ht
    rw [lift_period (prime_dvd_radical ht)]
    exact (mem_filter.mp hk).2 ⟨t,ht⟩

/-- Source-specific literal integer n from valid common m bounds; no floor
rounding. Distinct allowed primes or m do not conflate counted pairs. -/
theorem allowed_class_admissible {Q b p Y : ℕ} {n0 c A : ℤ} {a : ℕ→ℤ} (hQ : 0<Q)
    (hbase : (Q:ℤ)*n0=A+(b:ℤ)*c) {r : ℕ} (hr : r∈allowedClasses Q b n0 c a)
    (hp : p≡r [MOD Q*radical Q])
    (hlo : (Q:ℤ)≤A+(p:ℤ)*c) (hhi : A+(p:ℤ)*c≤(Q:ℤ)*(Y:ℤ)) :
    ∃ n : ℤ,admissibleN Q Y A c p n ∧ ∀ t∈Q.primeFactors,(n:ZMod t)≠(a t:ZMod t) := by
  obtain ⟨n,hn,ha⟩ := allowed_class_actual_n hbase hr hp
  have hdiv : (Q:ℤ)∣A+(p:ℤ)*c := ⟨n,hn.symm⟩
  obtain ⟨n',hn',huniq⟩ := eq1966_exists_unique hQ hdiv hlo hhi
  have hQ' : (0:ℤ)<Q := by exact_mod_cast hQ
  have he : n=n' := by
    apply mul_left_cancel₀ hQ'.ne'
    linarith only [hn,hn'.2.2]
  exact ⟨n',hn',by rwa [he] at ha⟩

#print axioms base_unit_exists
#print axioms allowedClasses_ratio
#print axioms allowedClasses_unit
#print axioms allowed_class_actual_n
#print axioms allowed_class_admissible
end
end DotJac20261227.StopLiftClasses177
