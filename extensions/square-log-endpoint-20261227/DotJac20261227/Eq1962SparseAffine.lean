import DotJac20261227.Eq1962SparsePattern

open Finset
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean OAI.Erdos970.ErdosVarianceLargeCount
open DotJac20261227.Eq1962SparsePattern

namespace DotJac20261227.Eq1962SparseAffine
noncomputable section
open scoped Classical

variable {T0 T1 : ℕ} [NeZero T0] [NeZero T1]

abbrev Domain (T0 T1 : ℕ) := ((ZMod T0)ˣ × (ZMod T1)ˣ) × (ZMod T0 × ZMod T1)

/-- Reconstruct the integer tuple (1961) from the two unit choices and TWO
assigned forbidden positions in (1959). beta and delta are their CRT lifts.
q and uH stand for q_A and H modulo T1, where each is a unit. -/
def render (beta : ZMod T0) (delta : ZMod T1) (q uH : (ZMod T1)ˣ) (a : Domain T0 T1) : Pattern :=
  let u := a.1.1
  let v := a.1.2
  let j0 := a.2.1
  let j1 := a.2.2
  (u.val.val, (beta-(u:ZMod T0)*j0).val, v.val.val,
    ((↑((v*q)⁻¹):ZMod T1)*delta-(uH:ZMod T1)*j1).val)

/-- The assigned positions really solve BOTH original affine congruences, not
just two abstract cardinality-matched tests. Projection to each prime divisor
of the corresponding modulus then preserves these equalities. -/
theorem render_equations (beta : ZMod T0) (delta : ZMod T1) (q uH : (ZMod T1)ˣ) (a : Domain T0 T1) :
    (((render beta delta q uH a).2.1:ℤ):ZMod T0) + (a.1.1:ZMod T0)*a.2.1 = beta ∧
    (a.1.2:ZMod T1)*(q:ZMod T1)*
      ((((render beta delta q uH a).2.2.2:ℤ):ZMod T1)+(uH:ZMod T1)*a.2.2) = delta := by
  constructor
  · simp only [render,Int.cast_natCast,ZMod.natCast_zmod_val,sub_add_cancel]
  · simp only [render,Int.cast_natCast,ZMod.natCast_zmod_val,sub_add_cancel]
    rw [← Units.val_mul,← mul_assoc,Units.mul_inv,one_mul]

theorem render_inj (beta : ZMod T0) (delta : ZMod T1) (q uH : (ZMod T1)ˣ) :
    Function.Injective (render beta delta q uH) := by
  rintro ⟨⟨u,v⟩,⟨a,b⟩⟩ ⟨⟨u',v'⟩,⟨a',b'⟩⟩ h
  simp only [render,Prod.mk.injEq,Nat.cast_inj] at h
  obtain ⟨hu,ha,hv,hb⟩ := h
  have he : u = u' := Units.ext (ZMod.val_injective T0 hu)
  have he' : v = v' := Units.ext (ZMod.val_injective T1 hv)
  subst u'
  subst v'
  have h0 := ZMod.val_injective T0 ha
  have h1 := ZMod.val_injective T1 hb
  have hm0 : (u:ZMod T0)*a = (u:ZMod T0)*a' := by linear_combination -h0
  have hm1 : (uH:ZMod T1)*b = (uH:ZMod T1)*b' := by linear_combination -h1
  have he0 := congrArg (fun x : ZMod T0 => (↑(u⁻¹) : ZMod T0)*x) hm0
  have he1 := congrArg (fun x : ZMod T1 => (↑(uH⁻¹) : ZMod T1)*x) hm1
  simp only [← mul_assoc,Units.inv_mul,one_mul] at he0 he1
  cases he0
  cases he1
  rfl

theorem render_mem (beta : ZMod T0) (delta : ZMod T1) (q uH : (ZMod T1)ˣ) (a : Domain T0 T1) :
    render beta delta q uH a ∈ allPatterns T0 T1 := by
  have hu {T : ℕ} [NeZero T] (u : (ZMod T)ˣ) : (u.val.val:ℤ) ∈ units T :=
    mem_map.mpr ⟨u.val.val,mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),ZMod.val_coe_unit_coprime _⟩,rfl⟩
  have hv {T : ℕ} [NeZero T] (v : ZMod T) : (v.val:ℤ) ∈ residues T :=
    mem_map.mpr ⟨v.val,mem_range.mpr (ZMod.val_lt _),rfl⟩
  exact mem_product.mpr ⟨hu _,mem_product.mpr ⟨hv _,mem_product.mpr ⟨hu _,hv _⟩⟩⟩

def testedPatterns (beta : ZMod T0) (delta : ZMod T1) (q uH : (ZMod T1)ˣ)
    (A : Finset (ZMod T0 × ZMod T1)) : Finset Pattern :=
  (univ.product A).map ⟨_,render_inj beta delta q uH⟩

theorem tested_subset (beta : ZMod T0) (delta : ZMod T1) (q uH : (ZMod T1)ˣ)
    (A : Finset (ZMod T0 × ZMod T1)) : testedPatterns beta delta q uH A ⊆ allPatterns T0 T1 := by
  intro v hv
  obtain ⟨a,_,rfl⟩ := mem_map.mp hv
  exact render_mem beta delta q uH a

theorem tested_card (beta : ZMod T0) (delta : ZMod T1) (q uH : (ZMod T1)ˣ)
    (A : Finset (ZMod T0 × ZMod T1)) :
    (testedPatterns beta delta q uH A).card = T0.totient * T1.totient * A.card := by
  simp only [testedPatterns,card_map,product_eq_sprod,card_product,card_univ,Fintype.card_prod,ZMod.card_units_eq_totient]

/-- Exact pushforward of the uniform (1961) law to any joint event of the
two residue classes in (1959), not just separate marginals or one-coordinate tests. -/
theorem tested_fraction (beta : ZMod T0) (delta : ZMod T1) (q uH : (ZMod T1)ˣ)
    (A : Finset (ZMod T0 × ZMod T1)) :
    ((testedPatterns beta delta q uH A).card:ℝ)/(patternCard T0 T1:ℝ) =
      (A.card:ℝ)/((T0:ℝ)*(T1:ℝ)) := by
  have h0 : 0<T0 := Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 : 0<T1 := Nat.pos_of_ne_zero (NeZero.ne _)
  have hn : (patternCard T0 T1:ℝ) ≠ 0 := by exact_mod_cast (patternCard_pos T0 T1 h0 h1).ne'
  have hd : (T0:ℝ)*(T1:ℝ) ≠ 0 := by positivity
  rw [tested_card,div_eq_div_iff hn hd]
  unfold patternCard
  push_cast
  ring

#print axioms render_equations
#print axioms render_inj
#print axioms tested_fraction
end
end DotJac20261227.Eq1962SparseAffine