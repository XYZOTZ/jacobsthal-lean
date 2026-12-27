import ResidueLifts177
import Mathlib

open Finset
open scoped BigOperators
namespace DotJac20261227.StoppedCongruence177
open JacobsthalQueue.ResidueLifts177
noncomputable section

/-- Original equation (1966), with c=q' m signed. The interval and
integrality conditions are precisely equivalent to a unique valid n. -/
def admissibleN (Q Y : ℕ) (A c : ℤ) (p : ℕ) (n : ℤ) : Prop :=
  1≤n ∧ n≤Y ∧ (Q:ℤ)*n-A=(p:ℤ)*c

theorem eq1966_exists_unique {Q Y p : ℕ} {A c : ℤ} (hQ : 0<Q)
    (hdiv : (Q:ℤ) ∣ A+(p:ℤ)*c)
    (hlo : (Q:ℤ)≤A+(p:ℤ)*c) (hhi : A+(p:ℤ)*c≤(Q:ℤ)*(Y:ℤ)) :
    ∃! n : ℤ, admissibleN Q Y A c p n := by
  obtain ⟨n,hn⟩ := hdiv
  have hQ' : (0:ℤ)<Q := by exact_mod_cast hQ
  rw [hn] at hlo hhi
  refine ⟨n,⟨?_,?_,?_⟩,?_⟩
  · by_contra hn'
    have hn0 : n≤0 := by omega
    have hh := mul_nonpos_of_nonneg_of_nonpos hQ'.le hn0
    linarith only [hlo,hh,hQ']
  · by_contra hn'
    have hh := mul_lt_mul_of_pos_left (lt_of_not_ge hn') hQ'
    exact (not_lt_of_ge hhi) hh
  · linarith only [hn]
  · intro n' hn'
    apply (mul_left_cancel₀ hQ'.ne')
    linarith only [hn,hn'.2.2]

theorem eq1966_valid_converse {Q Y p : ℕ} {A c n : ℤ} (hQ : 0<Q)
    (hn : admissibleN Q Y A c p n) :
    ((Q:ℤ) ∣ A+(p:ℤ)*c) ∧ (Q:ℤ)≤A+(p:ℤ)*c ∧ A+(p:ℤ)*c≤(Q:ℤ)*(Y:ℤ) := by
  have hQ' : (0:ℤ)<Q := by exact_mod_cast hQ
  have he : A+(p:ℤ)*c=(Q:ℤ)*n := by linarith only [hn.2.2]
  rw [he]
  exact ⟨⟨n,rfl⟩,by simpa only [mul_one] using mul_le_mul_of_nonneg_left hn.1 hQ'.le,
      mul_le_mul_of_nonneg_left hn.2.1 hQ'.le⟩

/-- The original m variable is unique for fixed n,p,q' (positive p,q'). -/
theorem eq1966_m_unique {Q p q' : ℕ} {A n m m' : ℤ}
    (hp : 0<p) (hq : 0<q')
    (h : (Q:ℤ)*n-A=(p:ℤ)*(q':ℤ)*m)
    (h' : (Q:ℤ)*n-A=(p:ℤ)*(q':ℤ)*m') : m=m' := by
  apply mul_left_cancel₀ (show (p:ℤ)*(q':ℤ)≠0 by positivity)
  exact h.symm.trans h'

/-- If the base record has a unit class modulo Q, all lifts are actual
integer n values, affine in the lift index. No rounded quotient. -/
theorem affine_lift {Q b : ℕ} {A c n0 k : ℤ} (h : (Q:ℤ)*n0=A+(b:ℤ)*c) :
    (Q:ℤ)*(n0+k*c)=A+((b:ℤ)+(Q:ℤ)*k)*c := by
  calc
    _ = (Q:ℤ)*n0+(Q:ℤ)*k*c := by ring
    _ = _ := by rw [h]; ring

/-- Period Q*rad(Q) preserves the actual avoided residues for factors t|rad(Q). -/
theorem lift_period {t R : ℕ} {n0 k c z : ℤ} (ht : t∣R) :
    ((n0+(k+(R:ℤ)*z)*c : ℤ):ZMod t)=((n0+k*c : ℤ):ZMod t) := by
  have hR : ((R:ℤ):ZMod t)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast ht)
  push_cast
  have hc : (R:ZMod t)=0 := by exact_mod_cast hR
  simp [hc]

/-- Exact one forbidden lift index in a field Z/tZ; proof works for
arbitrary signed n0,c,avoided class and uses only actual unit c. -/
theorem unit_affine_forbidden {t : ℕ} [NeZero t] (n0 c a : ℤ)
    (hc : IsUnit (c:ZMod t)) : ∃ f : Fin t, ∀ k : ℕ,
      ((n0+(k:ℤ)*c : ℤ):ZMod t)=(a:ZMod t) ↔ k%t=f.val := by
  obtain ⟨u,hu⟩ := hc
  let x : ZMod t := ((u⁻¹ : (ZMod t)ˣ):ZMod t)*((a:ZMod t)-(n0:ZMod t))
  refine ⟨⟨x.val,ZMod.val_lt x⟩,?_⟩
  intro k
  have hx : (x.val:ZMod t)=x := ZMod.natCast_zmod_val x
  have hcast : (k:ZMod t)=x ↔ k%t=x.val := by
    calc
      _ ↔ (k:ZMod t)=(x.val:ZMod t) := by rw [hx]
      _ ↔ k%t=x.val%t := ZMod.natCast_eq_natCast_iff _ _ _
      _ ↔ _ := by rw [Nat.mod_eq_of_lt (ZMod.val_lt x)]
  rw [←hcast,Int.cast_add,Int.cast_mul,Int.cast_natCast,←hu]
  constructor
  · intro h
    have he := congrArg (fun y : ZMod t ↦ ((u⁻¹:(ZMod t)ˣ):ZMod t)*(y-(n0:ZMod t))) h
    simpa [x,mul_add,add_sub_cancel_left,mul_comm,mul_left_comm,mul_assoc] using he
  · intro h
    rw [h]
    have he : x*(u:ZMod t)=(a:ZMod t)-(n0:ZMod t) := by
      dsimp [x]
      calc
        _ = (((u⁻¹:(ZMod t)ˣ):ZMod t)*(u:ZMod t))*((a:ZMod t)-(n0:ZMod t)) := by ring
        _ = _ := by simp
    rw [he]
    ring

/-- True lift grid of (1966) with signed q'm and exactly one prohibited
actual n residue per t dividing Q. Count and unit-class ratio exact. -/
theorem actual_lift_count (Q : ℕ) (_hQ : 0<Q) (n0 c : ℤ) (a : ℕ→ℤ)
    (hc : ∀ t∈Q.primeFactors,IsUnit (c:ZMod t)) :
    let R := ∏ t∈Q.primeFactors,t;
    #{k : Fin R | ∀ t : ↥Q.primeFactors,
      ((n0+(k.val:ℤ)*c:ℤ):ZMod t.val)≠(a t.val:ZMod t.val)} =
      ∏ t∈Q.primeFactors,(t-1) := by
  classical
  let U := Q.primeFactors
  have hp : ∀ t∈U,t.Prime := fun t ht ↦ Nat.prime_of_mem_primeFactors ht
  have hchoose : ∀ t : ↥U, ∃ f : Fin t.val, ∀ k : ℕ,
      ((n0+(k:ℤ)*c:ℤ):ZMod t.val)=(a t.val:ZMod t.val) ↔ k%t.val=f.val := by
    intro t
    let _ : NeZero t.val := ⟨(hp t.val t.property).ne_zero⟩
    exact unit_affine_forbidden n0 c (a t.val) (hc t.val t.property)
  choose f hf using hchoose
  have hh := allowed_lifts_count U id (fun t ht ↦ (hp t ht).pos)
    (fun p hp' r hr hneq ↦ (Nat.coprime_primes (hp p hp') (hp r hr)).mpr hneq)
    0 1 (fun _ _ ↦ Nat.coprime_one_left _) f
  simp only [zero_add,one_mul,id_eq] at hh
  change #{k : Fin (∏ t∈U,t) | ∀ t : ↥U,
    ((n0+(k.val:ℤ)*c:ℤ):ZMod t.val)≠(a t.val:ZMod t.val)}=∏ t∈U,(t-1)
  convert hh using 1
  congr 1
  ext k
  simp only [mem_filter,mem_univ,true_and,ne_eq,hf]

theorem actual_lift_ratio (Q : ℕ) (hQ : 0<Q) (n0 c : ℤ) (a : ℕ→ℤ)
    (hc : ∀ t∈Q.primeFactors,IsUnit (c:ZMod t)) :
    let R := ∏ t∈Q.primeFactors,t;
    ((#{k : Fin R | ∀ t : ↥Q.primeFactors,
      ((n0+(k.val:ℤ)*c:ℤ):ZMod t.val)≠(a t.val:ZMod t.val)}:ℕ):ℝ)/((Q*R).totient:ℝ)=1/(Q:ℝ) := by
  have h := actual_lift_count Q hQ n0 c a hc
  dsimp only at h ⊢
  rw [h]
  exact prime_lift_unit_ratio Q hQ

/-- Unit Q permits exact equivalence between forbidden original n residue
and the literal congruence p q' m = Q a_t - A at t. -/
theorem avoidance_iff {t Q p : ℕ} {A c n a : ℤ} (h : (Q:ℤ)*n-A=(p:ℤ)*c)
    (hQ : IsUnit (Q:ZMod t)) :
    (n:ZMod t)=(a:ZMod t) ↔ (p:ZMod t)*(c:ZMod t)=(Q:ZMod t)*(a:ZMod t)-(A:ZMod t) := by
  obtain ⟨u,hu⟩ := hQ
  have he := congrArg (fun z : ℤ ↦ (z:ZMod t)) h
  push_cast at he
  rw [←hu] at he ⊢
  constructor
  · intro hn
    rw [←hn]
    exact he.symm
  · intro hp
    have hmul : (u:ZMod t)*(n:ZMod t)=(u:ZMod t)*(a:ZMod t) := by
      rw [hp] at he
      simpa only [sub_add_cancel] using congrArg (fun x : ZMod t ↦ x+(A:ZMod t)) he
    have h' := congrArg (fun x : ZMod t ↦ ((u⁻¹:(ZMod t)ˣ):ZMod t)*x) hmul
    simpa [←mul_assoc] using h'

/-- Exact prime unit class to exclude when nonconforming RHS and c unit. -/
theorem forbidden_prime_unit {t : ℕ} [NeZero t] (C B : ZMod t)
    (hC : IsUnit C) (hB : IsUnit B) :
    ∃ b : ℕ, IsUnit (b:ZMod t) ∧ ∀ p : ℕ,
      (p:ZMod t)*C=B ↔ p≡b [MOD t] := by
  obtain ⟨u,hu⟩ := hC
  obtain ⟨v,hv⟩ := hB
  let b : (ZMod t)ˣ := v*u⁻¹
  refine ⟨(b:ZMod t).val,?_,?_⟩
  · rw [ZMod.natCast_zmod_val]
    exact b.isUnit
  · intro p
    rw [←ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,←hu,←hv]
    constructor
    · intro h
      have h' := congrArg (fun x : ZMod t ↦ x*((u⁻¹:(ZMod t)ˣ):ZMod t)) h
      simpa [b,mul_assoc] using h'
    · intro h
      rw [h]
      simp [b,mul_assoc]

#print axioms eq1966_exists_unique
#print axioms eq1966_m_unique
#print axioms actual_lift_count
#print axioms actual_lift_ratio
#print axioms avoidance_iff
#print axioms forbidden_prime_unit
end
end DotJac20261227.StoppedCongruence177
