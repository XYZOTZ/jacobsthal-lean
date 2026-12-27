import ConditionedColumn160
import Mathlib
open Finset
open scoped BigOperators
namespace JacobsthalQueue.ResidueLifts177
noncomputable section
open ConditionedColumn
variable {P : Type*} [DecidableEq P]

/-- Affine reindexing of a complete product residue grid is bijective
when its multiplier is coprime to every selected pairwise-coprime modulus. -/
theorem affine_residue_bijection (U : Finset P) (q : P→ℕ)
    (hq : ∀ p∈U,0<q p) (hc : ∀ p∈U,∀ r∈U,p≠r → (q p).Coprime (q r))
    (offset step : ℕ) (hs : ∀ p∈U,step.Coprime (q p)) :
    Function.Bijective (fun k : Fin (∏ p∈U,q p) => fun p : ↥U =>
      (⟨(offset+step*k.val)%q p.val,Nat.mod_lt _ (hq p.val p.property)⟩ : Fin (q p.val))) := by
  classical
  let d := ∏ p∈U,q p
  let f (k : Fin d) (p : ↥U) : Fin (q p.val) := ⟨(offset+step*k.val)%q p.val,Nat.mod_lt _ (hq p.val p.property)⟩
  have hd : 0<d := prod_pos (fun p hp=>hq p hp)
  have hs' : step.Coprime d := Nat.coprime_prod_right_iff.mpr hs
  have hf : Function.Injective f := by
    intro a b he
    apply Fin.ext
    have hmod : Nat.ModEq d (offset+step*a.val) (offset+step*b.val) :=
      modEq_product U q hc (fun p hp => congrArg Fin.val (congrFun he ⟨p,hp⟩))
    have hmul := Nat.ModEq.add_left_cancel' offset hmod
    have aux (x y : Fin d) (hxy : x.val ≤ y.val) (hm : Nat.ModEq d (step*x.val) (step*y.val)) : x.val=y.val := by
      have hdiv := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left step hxy)).mp hm
      rw [← Nat.mul_sub_left_distrib] at hdiv
      have hg := hs'.symm.dvd_of_dvd_mul_left hdiv
      have hz := Nat.eq_zero_of_dvd_of_lt hg (show y.val-x.val<d by omega)
      omega
    by_cases hab : a.val ≤ b.val
    · exact aux a b hab hmul
    · exact (aux b a (by omega) hmul.symm).symm
  apply (Fintype.bijective_iff_injective_and_card f).mpr
  refine ⟨hf,?_⟩
  simp only [Fintype.card_fin,Fintype.card_pi]
  change d=∏ p∈U.attach,q p.val
  exact (prod_attach U q).symm

/-- Exact allowed lifts: each excluded residue discards one coordinate
from the independent CRT grid. This is the finite combinatorial content
of the allowed-lift calculation in §177.3. -/
theorem allowed_lifts_count (U : Finset P) (q : P→ℕ)
    (hq : ∀ p∈U,0<q p) (hc : ∀ p∈U,∀ r∈U,p≠r → (q p).Coprime (q r))
    (offset step : ℕ) (hs : ∀ p∈U,step.Coprime (q p)) (a : ∀ p : ↥U,Fin (q p.val)) :
    #{k : Fin (∏ p∈U,q p) | ∀ p : ↥U,(offset+step*k.val)%q p.val≠(a p).val} = ∏ p∈U,(q p-1) := by
  classical
  let d := ∏ p∈U,q p
  let f (k : Fin d) (p : ↥U) : Fin (q p.val) := ⟨(offset+step*k.val)%q p.val,Nat.mod_lt _ (hq p.val p.property)⟩
  let S : Finset (Fin d) := univ.filter fun k => ∀ p : ↥U,(offset+step*k.val)%q p.val≠(a p).val
  let T := Fintype.piFinset (fun p : ↥U => univ.erase (a p))
  have hf : Function.Bijective f := affine_residue_bijection U q hq hc offset step hs
  have he : S.image f=T := by
    ext x
    constructor
    · intro hx
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
      apply Fintype.mem_piFinset.mpr
      intro p
      exact mem_erase.mpr ⟨fun h => (mem_filter.mp hk).2 p (congrArg Fin.val h),mem_univ _⟩
    · intro hx
      obtain ⟨k,rfl⟩ := hf.2 x
      apply mem_image.mpr
      refine ⟨k,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      intro p he
      exact (mem_erase.mp (Fintype.mem_piFinset.mp hx p)).1 (Fin.ext he)
  change S.card = _
  rw [← card_image_of_injective S hf.1,he]
  unfold T
  rw [Fintype.card_piFinset]
  simp only [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  exact prod_attach U (fun p=>q p-1)

/-- For the actual squarefree radical of the rational denominator Q0,
Euler's formula gives the exact allowed CRT-lift proportion 1/Q0 among
unit classes modulo Q0·rad(Q0), as stated in Section 177.3. The numerator
is precisely the allowed-lift count for prime moduli above. -/
theorem prime_lift_unit_ratio (Q0 : ℕ) (hQ0 : 0<Q0) :
    let R := ∏ p∈Q0.primeFactors,p
    ((∏ p∈Q0.primeFactors,(p-1):ℕ):ℝ)/((Q0*R).totient:ℝ)=1/(Q0:ℝ) := by
  classical
  let U := Q0.primeFactors
  let R := ∏ p∈U,p
  have hp (p : ℕ) (h : p∈U) := Nat.prime_of_mem_primeFactors h
  have hR : 0<R := prod_pos (fun p h=>(hp p h).pos)
  have hRF : R.primeFactors=U := Nat.primeFactors_prod hp
  have hQF : (Q0*R).primeFactors=U := by rw [Nat.primeFactors_mul hQ0.ne' hR.ne',hRF]; exact union_self U
  have he : ((Q0*R).totient:ℝ) = ((Q0:ℝ)*(R:ℝ))*∏ p∈U,(1-(p:ℝ)⁻¹) := by
    have H := Nat.totient_eq_mul_prod_factors (Q0*R)
    rw [hQF] at H
    have HH := congrArg (fun x : ℚ => (x:ℝ)) H
    push_cast at HH
    exact HH
  have hprod : (R:ℝ)*(∏ p∈U,(1-(p:ℝ)⁻¹)) = ((∏ p∈U,(p-1):ℕ):ℝ) := by
    simp only [R,Nat.cast_prod]
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p h
    rw [Nat.cast_sub (hp p h).one_le,Nat.cast_one]
    have hp0 : (p:ℝ)≠0 := by exact_mod_cast (hp p h).ne_zero
    field_simp
  have hcount : 0 < ((∏ p∈U,(p-1):ℕ):ℝ) := by
    exact_mod_cast prod_pos (fun p h => Nat.sub_pos_of_lt (hp p h).one_lt)
  change ((∏ p∈U,(p-1):ℕ):ℝ)/((Q0*R).totient:ℝ)=1/(Q0:ℝ)
  rw [he,mul_assoc,hprod]
  field_simp
end
end JacobsthalQueue.ResidueLifts177




