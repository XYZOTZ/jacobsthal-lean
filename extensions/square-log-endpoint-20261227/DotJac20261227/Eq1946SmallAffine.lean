import DotJac20261227.Eq1946SmallJoint

/-! Small-height local congruences (1959). The actual m-coordinate is
m=A+n, n in a genuine finite integer index interval. The first family
uses u=1,h=p,A=0 and column k0; the second uses u=p*q_A,h=H and column m.
Both use the same affine argument, including collisions between two tests. -/
namespace DotJac20261227.Eq1946SmallAffine
open Finset
open scoped Classical BigOperators
noncomputable section

variable {t : ℕ} [NeZero t]

def affine (A beta : ZMod t) (u h : (ZMod t)ˣ) (j : ZMod t) : ℕ :=
  (((↑(u⁻¹):ZMod t)*beta-A)-(h:ZMod t)*j).val

def forbidden (A beta : ZMod t) (u h : (ZMod t)ˣ) (S : Finset ℤ) : Finset ℕ :=
  (S.image (fun j : ℤ => (j : ZMod t))).image (affine A beta u h)

theorem affine_lt (A beta : ZMod t) (u h : (ZMod t)ˣ) (j : ZMod t) :
    affine A beta u h j<t := ZMod.val_lt _

theorem affine_inj (A beta : ZMod t) (u h : (ZMod t)ˣ) :
    Function.Injective (affine A beta u h) := by
  intro j k hjk
  have hh := ZMod.val_injective t hjk
  change (((↑(u⁻¹):ZMod t)*beta-A)-(h:ZMod t)*j) =
    (((↑(u⁻¹):ZMod t)*beta-A)-(h:ZMod t)*k) at hh
  have hm : (h:ZMod t)*j=(h:ZMod t)*k := by linear_combination -hh
  have he := congrArg (fun a : ZMod t => (↑(h⁻¹):ZMod t)*a) hm
  simpa only [←mul_assoc,Units.inv_mul,one_mul] using he

/-- The literal affine equation on translated true integer rows. -/
theorem test_iff (A beta : ZMod t) (u h : (ZMod t)ˣ) (n : ℕ) (j : ℤ) :
    (u:ZMod t)*(A+(n:ZMod t)+(h:ZMod t)*(j:ZMod t))=beta ↔
      n%t=affine A beta u h (j:ZMod t) := by
  unfold affine
  have he : n%t=(((↑(u⁻¹):ZMod t)*beta-A)-(h:ZMod t)*(j:ZMod t)).val ↔
      (n:ZMod t)=((↑(u⁻¹):ZMod t)*beta-A)-(h:ZMod t)*(j:ZMod t) := by
    rw [← ZMod.val_natCast]
    exact (ZMod.val_injective t).eq_iff
  rw [he]
  constructor
  · intro hx
    have h' := congrArg (fun x : ZMod t => (↑(u⁻¹):ZMod t)*x) hx
    simp only [←mul_assoc,Units.inv_mul,one_mul] at h'
    linear_combination h'
  · intro hx
    rw [hx]
    have hm : A+((↑(u⁻¹):ZMod t)*beta-A-(h:ZMod t)*(j:ZMod t))+
        (h:ZMod t)*(j:ZMod t)=(↑(u⁻¹):ZMod t)*beta := by ring
    rw [hm,←mul_assoc,Units.mul_inv,one_mul]

theorem forbidden_mem_iff (A beta : ZMod t) (u h : (ZMod t)ˣ) (S : Finset ℤ) (n : ℕ) :
    n%t∈forbidden A beta u h S ↔
      ∃ j∈S,(u:ZMod t)*(A+(n:ZMod t)+(h:ZMod t)*(j:ZMod t))=beta := by
  unfold forbidden
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨a,⟨j,hj,rfl⟩,ha⟩
    exact ⟨j,hj,(test_iff A beta u h n j).mpr ha.symm⟩
  · rintro ⟨j,hj,he⟩
    exact ⟨(j:ZMod t),⟨j,hj,rfl⟩,((test_iff A beta u h n j).mp he).symm⟩

theorem forbidden_subset (A beta : ZMod t) (u h : (ZMod t)ˣ) (S : Finset ℤ) :
    forbidden A beta u h S ⊆ range t := by
  intro x hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (affine_lt A beta u h j)

/-- Local forbidden count is independent of BOTH unit choices and all
translations. Coincident test positions are counted only once. -/
theorem forbidden_card (A beta : ZMod t) (u h : (ZMod t)ˣ) (S : Finset ℤ) :
    (forbidden A beta u h S).card=(S.image (fun j : ℤ=>(j:ZMod t))).card := by
  unfold forbidden
  exact card_image_of_injective _ (affine_inj A beta u h)

theorem forbidden_card_le (A beta : ZMod t) (u h : (ZMod t)ˣ) (S : Finset ℤ) :
    (forbidden A beta u h S).card≤S.card := by
  rw [forbidden_card]
  exact card_image_le

theorem two_exact (A beta : ZMod t) (u h : (ZMod t)ˣ) (j k : ℤ) :
    (forbidden A beta u h {j,k}).card =
      if (j:ZMod t)=(k:ZMod t) then 1 else 2 := by
  rw [forbidden_card,image_insert,image_singleton]
  by_cases h' : (j:ZMod t)=(k:ZMod t) <;> simp [h']

def allowed (A beta : ZMod t) (u h : (ZMod t)ˣ) (S : Finset ℤ) : Finset ℕ :=
  range t \ forbidden A beta u h S

theorem allowed_mem_iff (A beta : ZMod t) (u h : (ZMod t)ˣ) (S : Finset ℤ) (n : ℕ) :
    n%t∈allowed A beta u h S ↔
      ∀ j∈S,(u:ZMod t)*(A+(n:ZMod t)+(h:ZMod t)*(j:ZMod t))≠beta := by
  have h : n%t∈range t := mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne t)))
  rw [allowed,mem_sdiff,forbidden_mem_iff,and_iff_right h]
  push Not
  rfl

theorem allowed_card (A beta : ZMod t) (u h : (ZMod t)ˣ) (S : Finset ℤ) :
    (allowed A beta u h S).card=t-(S.image (fun j : ℤ=>(j:ZMod t))).card := by
  unfold allowed
  rw [card_sdiff_of_subset (forbidden_subset A beta u h S),card_range,forbidden_card]

/-- In particular a zero local retention factor makes the true event empty,
not just a reference probability of zero with an uncontrolled ratio. -/
theorem zero_retention (A beta : ZMod t) (u h : (ZMod t)ˣ) (S : Finset ℤ)
    (hzero : (S.image (fun j : ℤ=>(j:ZMod t))).card=t) (n : ℕ) :
    ∃ j∈S,(u:ZMod t)*(A+(n:ZMod t)+(h:ZMod t)*(j:ZMod t))=beta := by
  have hempty : allowed A beta u h S=∅ := by
    apply card_eq_zero.mp
    rw [allowed_card,hzero,Nat.sub_self]
  have hn : ¬ n%t∈allowed A beta u h S := by rw [hempty]; simp
  rw [allowed_mem_iff] at hn
  push Not at hn
  exact hn

end
end DotJac20261227.Eq1946SmallAffine

