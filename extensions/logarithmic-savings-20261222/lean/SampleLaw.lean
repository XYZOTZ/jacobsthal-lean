import SampleKernel
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
open Finset
open scoped BigOperators
namespace JacobsthalQueue.Sampling
noncomputable section
variable {P : Type*} [Fintype P] [DecidableEq P] {m : ℕ}
abbrev Pick (m : ℕ) (P : Type*) := (Fin m × P) → Bool
def coin (Δ : P→ℝ) (t : P) (b : Bool) : ℝ := if b then 1/Δ t else 1-1/Δ t
def activation (Δ : P→ℝ) (t : P) (b : Bool) : ℝ := if b then Δ t else 0
def factor (Δ : P→ℝ) (x : Fin m→P) (u : Fin m×P) (b : Bool) : ℝ :=
    if u.2=x u.1 then activation Δ u.2 b else 1
def law (Δ : P→ℝ) (ω : Pick m P) := ∏ u,coin Δ u.2 (ω u)
def score (Δ : P→ℝ) (x : Fin m→P) (ω : Pick m P) := ∏ u,factor Δ x u (ω u)
def avg {Ω : Type*} [Fintype Ω] (μ X : Ω→ℝ) := ∑ s,μ s*X s

theorem one_coin (Δ : P→ℝ) (hd : ∀ t,1≤Δ t) (t : P) :
    (∀ b,0≤coin Δ t b) ∧ (∑ b : Bool,coin Δ t b)=1 ∧
      (∑ b : Bool,coin Δ t b*activation Δ t b)=1 ∧
      (∑ b : Bool,coin Δ t b*activation Δ t b*activation Δ t b)=Δ t := by
  have h := hd t
  have h0 : 0<Δ t := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · intro b;cases b
    · change 0≤1-1/Δ t
      exact sub_nonneg.mpr ((div_le_iff₀ h0).mpr (by simpa using h))
    · exact (div_pos zero_lt_one h0).le
  · simp [coin]
  · simp [coin,activation,h0.ne']
  · simp [coin,activation,h0.ne']

theorem probability_law (Δ : P→ℝ) (hΔ : ∀ t,1≤Δ t) :
    (∀ ω : Pick m P,0≤law Δ ω) ∧ ∑ ω : Pick m P,law Δ ω=1 := by
  constructor
  · intro ω;exact Finset.prod_nonneg fun (u : Fin m×P) _ => (one_coin Δ hΔ u.2).1 _
  · unfold law
    rw [← Fintype.prod_sum (fun (u : Fin m×P) (b : Bool) => coin Δ u.2 b)]
    simp only [(one_coin Δ hΔ _).2.1,Finset.prod_const_one]

theorem expected_score (Δ : P→ℝ) (hΔ : ∀ t,1≤Δ t) (x : Fin m→P) :
    avg (law Δ) (score Δ x)=1 := by
  classical
  have one (u : Fin m×P) : ∑ b : Bool,coin Δ u.2 b*factor Δ x u b=1 := by
    by_cases h : u.2=x u.1
    · simpa only [factor,if_pos h] using (one_coin Δ hΔ u.2).2.2.1
    · simpa only [factor,if_neg h,mul_one] using (one_coin Δ hΔ u.2).2.1
  unfold avg law score
  simp only [←Finset.prod_mul_distrib]
  rw [←Fintype.prod_sum (fun (u : Fin m×P) b => coin Δ u.2 b*factor Δ x u b)]
  simp only [one,Finset.prod_const_one]

theorem expected_pair (Δ : P→ℝ) (hΔ : ∀ t,1≤Δ t) (x y : Fin m→P) :
    avg (law Δ) (fun ω => score Δ x ω*score Δ y ω)=
       ∏ j,if x j=y j then Δ (x j) else 1 := by
  classical
  have one (u : Fin m×P) :
      (∑ b : Bool,coin Δ u.2 b*factor Δ x u b*factor Δ y u b)=
        if u.2=x u.1 ∧ u.2=y u.1 then Δ u.2 else 1 := by
    by_cases hx : u.2=x u.1 <;> by_cases hy : u.2=y u.1
    · simpa only [factor,if_pos hx,if_pos hy,if_pos (show u.2=x u.1 ∧ u.2=y u.1 from ⟨hx,hy⟩)] using (one_coin Δ hΔ u.2).2.2.2
    · simpa only [factor,if_pos hx,if_neg hy,mul_one,if_neg (show ¬(u.2=x u.1 ∧ u.2=y u.1) from fun h => hy h.2)] using (one_coin Δ hΔ u.2).2.2.1
    · simpa only [factor,if_neg hx,if_pos hy,mul_one,if_neg (show ¬(u.2=x u.1 ∧ u.2=y u.1) from fun h => hx h.1)] using (one_coin Δ hΔ u.2).2.2.1
    · simpa [factor,hx,hy] using (one_coin Δ hΔ u.2).2.1
  have one_layer (j : Fin m) : (∏ t : P,if t=x j ∧ t=y j then Δ t else 1)=
      if x j=y j then Δ (x j) else 1 := by
    by_cases eq : x j=y j
    · simp [eq]
    · have hn (t : P) : ¬(t=x j ∧ t=y j) := fun h => eq (h.1.symm.trans h.2)
      simp [hn,eq]
  unfold avg law score
  simp only [←mul_assoc,←Finset.prod_mul_distrib]
  rw [←Fintype.prod_sum (fun (u : Fin m×P) b => coin Δ u.2 b*factor Δ x u b*factor Δ y u b)]
  simp_rw [one]
  rw [←Finset.univ_product_univ, Finset.prod_product]
  simp only [one_layer]
end
end JacobsthalQueue.Sampling
