import DotJac20261227.Eq1946SmallFullLaw

/-! Exact source-coordinate label map for (1959) and finite pushforward.
This connects literal p,m,k0 samples to the high-moment class event space;
no third-party or probabilistic assumption is used. -/
namespace DotJac20261227.Eq1946SmallPushforward
open Finset DotJac20261227.Eq1946SmallFullLaw DotJac20261227.Eq1946SmallRealRows
open scoped BigOperators Classical
noncomputable section

def label0 {t : ℕ} (beta : ZMod t) (p : (ZMod t)ˣ) (k : ℕ) : ZMod t :=
  (↑(p⁻¹):ZMod t)*(beta-(k:ZMod t))

def label1 {t : ℕ} (A beta : ZMod t) (u h : (ZMod t)ˣ) (n : ℕ) : ZMod t :=
  (↑(h⁻¹):ZMod t)*((↑(u⁻¹):ZMod t)*beta-A-(n:ZMod t))

theorem label0_eq {t : ℕ} (beta : ZMod t) (p : (ZMod t)ˣ) (k : ℕ) (j : ℤ) :
    (j:ZMod t)=label0 beta p k ↔ (k:ZMod t)+(p:ZMod t)*(j:ZMod t)=beta := by
  unfold label0
  constructor
  · intro hj
    rw [hj,←mul_assoc,Units.mul_inv,one_mul]
    ring
  · intro hj
    have h := congrArg (fun z:ZMod t=>(↑(p⁻¹):ZMod t)*(z-(k:ZMod t))) hj
    rw [add_sub_cancel_left,←mul_assoc,Units.inv_mul,one_mul] at h
    exact h

theorem label1_eq {t : ℕ} (A beta : ZMod t) (u h : (ZMod t)ˣ) (n : ℕ) (j : ℤ) :
    (j:ZMod t)=label1 A beta u h n ↔
    (u:ZMod t)*(A+(n:ZMod t)+(h:ZMod t)*(j:ZMod t))=beta := by
  unfold label1
  constructor
  · intro hj
    rw [hj,←mul_assoc,Units.mul_inv,one_mul]
    have hh : A+(n:ZMod t)+((↑(u⁻¹):ZMod t)*beta-A-(n:ZMod t)) =
        (↑(u⁻¹):ZMod t)*beta := by ring
    rw [hh,←mul_assoc,Units.mul_inv,one_mul]
  · intro hj
    have hh := congrArg (fun z:ZMod t=>(↑(u⁻¹):ZMod t)*z) hj
    simp only [←mul_assoc,Units.inv_mul,one_mul] at hh
    have he : (h:ZMod t)*(j:ZMod t)=(↑(u⁻¹):ZMod t)*beta-A-(n:ZMod t) := by
      linear_combination hh
    have he' := congrArg (fun z:ZMod t=>(↑(h⁻¹):ZMod t)*z) he
    simpa only [←mul_assoc,Units.inv_mul,one_mul] using he'

def residue (H : ℕ) (A : ℤ) (b0 b1 : ∀t:ℕ,ZMod t)
    (p0 u1 h1 : ∀t:ℕ,(ZMod t)ˣ) (n k t : ℕ) : ZMod t :=
  if t∣H then label0 (b0 t) (p0 t) k else label1 (A:ZMod t) (b1 t) (u1 t) (h1 t) n

def finResidue (H : ℕ) (A : ℤ) (b0 b1 : ∀t:ℕ,ZMod t)
    (p0 u1 h1 : ∀t:ℕ,(ZMod t)ˣ) (n k t : ℕ) (ht : 0<t) : Fin t :=
  let _ : NeZero t := ⟨ht.ne'⟩
  ⟨(residue H A b0 b1 p0 u1 h1 n k t).val,ZMod.val_lt _⟩

theorem finResidue_val_eq (H : ℕ) (A : ℤ) (b0 b1 : ∀t:ℕ,ZMod t)
    (p0 u1 h1 : ∀t:ℕ,(ZMod t)ˣ) (n k t : ℕ) (ht : 0<t) (j : ℕ) :
    (finResidue H A b0 b1 p0 u1 h1 n k t ht).val=j%t ↔
      (j:ZMod t)=residue H A b0 b1 p0 u1 h1 n k t := by
  let _ : NeZero t := ⟨ht.ne'⟩
  unfold finResidue
  change _ = _ ↔ _
  rw [←ZMod.val_natCast]
  exact (ZMod.val_injective t).eq_iff.trans eq_comm

/-- All imposed class events in label space are exactly the two actual
integer-row events. This is the pointwise preimage equality required
before any finite weighted pushforward to a class-moment sample space. -/
theorem class_preimage (J H : ℕ) (A : ℤ)
    (T0 B0 S0 B1 S1 : Finset ℕ)
    (hb0 : ∀t∈B0,t∣H) (hs0 : ∀t∈S0,t∣H)
    (hb1 : ∀t∈B1,¬t∣H) (hs1 : ∀t∈S1,¬t∣H)
    (b0 b1 : ∀t:ℕ,ZMod t) (p0 u1 h1 : ∀t:ℕ,(ZMod t)ˣ)
    (j0 j1 : ℕ→ℤ) (P : Finset ℤ) (n k : ℕ) :
    (n∈actualEvent J H A B1 S1 b1 u1 h1 j1 P ∧
      k∈actualKEvent T0 B0 S0 b0 p0 j0 P) ↔
     n∈range J ∧ (A+(n:ℤ)).natAbs.Coprime H ∧
     k∈range (∏t∈T0,t) ∧
     (∀ t∈B0∪B1,(if t∣H then (j0 t:ZMod t) else (j1 t:ZMod t))=
         residue H A b0 b1 p0 u1 h1 n k t) ∧
     (∀ t∈S0∪S1,∀ i∈P,(i:ZMod t)≠residue H A b0 b1 p0 u1 h1 n k t) := by
  simp only [actualEvent,actualKEvent,mem_filter]
  constructor
  · rintro ⟨⟨hn,hc,hb1',hs1'⟩,⟨hk,hb0',hs0'⟩⟩
    refine ⟨hn,hc,hk,?_,?_⟩
    · intro t ht
      rcases mem_union.mp ht with ht|ht
      · simp only [residue,ite_eq_left (hb0 t ht)]
        exact (label0_eq _ _ _ _).mpr (hb0' t ht)
      · simp only [residue,ite_eq_right (hb1 t ht)]
        exact (label1_eq _ _ _ _ _ _).mpr (hb1' t ht)
    · intro t ht i hi he
      rcases mem_union.mp ht with ht|ht
      · rw [residue,ite_eq_left (hs0 t ht)] at he
        exact hs0' t ht i hi ((label0_eq _ _ _ _).mp he)
      · rw [residue,ite_eq_right (hs1 t ht)] at he
        exact hs1' t ht i hi ((label1_eq _ _ _ _ _ _).mp he)
  · rintro ⟨hn,hc,hk,hb,hs⟩
    refine ⟨⟨hn,hc,?_,?_⟩,⟨hk,?_,?_⟩⟩
    · intro t ht
      have he := hb t (mem_union_right _ ht)
      simp only [residue,ite_eq_right (hb1 t ht)] at he
      exact (label1_eq _ _ _ _ _ _).mp he
    · intro t ht i hi he
      have hn' := hs t (mem_union_right _ ht) i hi
      rw [residue,ite_eq_right (hs1 t ht)] at hn'
      exact hn' ((label1_eq _ _ _ _ _ _).mpr he)
    · intro t ht
      have he := hb t (mem_union_left _ ht)
      simp only [residue,ite_eq_left (hb0 t ht)] at he
      exact (label0_eq _ _ _ _).mp he
    · intro t ht i hi he
      have hn' := hs t (mem_union_left _ ht) i hi
      rw [residue,ite_eq_left (hs0 t ht)] at hn'
      exact hn' ((label0_eq _ _ _ _).mpr he)

def pushMass {Ω Γ : Type*} [DecidableEq Γ] (U : Finset Ω)
    (μ : Ω→ℝ) (f : Ω→Γ) (b : Γ) : ℝ :=
  ∑ a∈U, if f a=b then μ a else 0

/-- Exact weighted pushforward against an arbitrary class event. -/
theorem push_event {Ω Γ : Type*} [DecidableEq Γ] (U : Finset Ω) (V : Finset Γ)
    (μ : Ω→ℝ) (f : Ω→Γ) (E : Γ→Prop)
    (hf : ∀a∈U,f a∈V) :
    (∑ b∈V,if E b then pushMass U μ f b else 0)=
      ∑ a∈U,if E (f a) then μ a else 0 := by
  classical
  unfold pushMass
  have he : (∑ b∈V,if E b then ∑ a∈U,if f a=b then μ a else 0 else 0)=
      ∑ b∈V,∑ a∈U,if E b ∧ f a=b then μ a else 0 := by
    apply sum_congr rfl
    intro b _
    by_cases he : E b <;> simp [he]
  rw [he,sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_eq_single (f a)]
  · by_cases he : E (f a) <;> simp [he]
  · intro b _ hne
    have hne' : f a≠b := Ne.symm hne
    simp [hne']
  · intro hno
    exact (hno (hf a ha)).elim

end
end DotJac20261227.Eq1946SmallPushforward
