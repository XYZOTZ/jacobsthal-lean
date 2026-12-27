import DotJac20261227.Eq1946SmallPushforward

/-! Exact finite pushforward of the actual small-H source sample.
A valid coordinate decoder needs only the pointwise class preimage;
the nested integer sample count and all normalization factors follow. -/
namespace DotJac20261227.Eq1946SmallPushMass
open Finset DotJac20261227.Eq1946SmallPushforward
open scoped BigOperators Classical
noncomputable section

def samples {U : Type*} [DecidableEq U] (choices : Finset U) (M K : Finset ℕ) :
    Finset (U × (ℕ×ℕ)) := choices.product (M.product K)

theorem nested_count {U : Type*} [DecidableEq U]
    (choices : Finset U) (M K : Finset ℕ)
    (R : U→Finset ℕ) (L : U→ℕ→Finset ℕ)
    (E : U×(ℕ×ℕ)→Prop) (w : ℝ)
    (hR : ∀ a∈choices,R a⊆M)
    (hL : ∀ a∈choices,∀ n∈R a,L a n⊆K)
    (hE : ∀ a∈choices,∀ n∈M,∀ k∈K,E (a,(n,k)) ↔ n∈R a ∧ k∈L a n) :
    (∑ s∈samples choices M K,if E s then w else 0) =
      ∑ a∈choices,∑ n∈R a,((L a n).card:ℝ)*w := by
  classical
  simp only [samples,product_eq_sprod,sum_product]
  apply sum_congr rfl
  intro a ha
  have hlocal (n : ℕ) (hn : n∈M) :
      (∑ k∈K,if E (a,(n,k)) then w else 0) =
        if n∈R a then ((L a n).card:ℝ)*w else 0 := by
    by_cases hr : n∈R a
    · rw [ite_eq_left hr]
      have he : (∑ k∈K,if E (a,(n,k)) then w else 0)=
          ∑ k∈K.filter (fun k=>k∈L a n),w := by
        rw [sum_filter]
        apply sum_congr rfl
        intro k hk
        by_cases hl : k∈L a n
        · rw [ite_eq_left ((hE a ha n hn k hk).mpr ⟨hr,hl⟩),ite_eq_left hl]
        · rw [ite_eq_right (fun he=>hl ((hE a ha n hn k hk).mp he).2),ite_eq_right hl]
      have hf : K.filter (fun k=>k∈L a n)=L a n := by
        ext k
        simp only [mem_filter]
        exact and_iff_right_of_imp (fun hk=>hL a ha n hr hk)
      rw [he,hf,sum_const,nsmul_eq_mul]
    · rw [ite_eq_right hr]
      apply sum_eq_zero
      intro k hk
      rw [ite_eq_right (fun he=>hr ((hE a ha n hn k hk).mp he).1)]
  calc
    _ = ∑ n∈M,if n∈R a then ((L a n).card:ℝ)*w else 0 := sum_congr rfl hlocal
    _ = ∑ n∈M.filter (fun n=>n∈R a),((L a n).card:ℝ)*w := by rw [sum_filter]
    _ = _ := by
      congr 1
      ext n
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun hn=>hR a ha hn)

/-- Any actual coordinate decoder into the finite moment population with
the exact pointwise class preimage yields the stated finite positive measure.
All three counting layers and the H/(J φ(H)), |choices| and |K| factors
are present; no equality of event probabilities is a premise. -/
theorem source_mass_identity {U Γ : Type*} [DecidableEq U] [DecidableEq Γ]
    (choices : Finset U) (M K : Finset ℕ)
    (R : U→Finset ℕ) (L : U→ℕ→Finset ℕ) (W : ℝ)
    (V : Finset Γ) (f : U×(ℕ×ℕ)→Γ) (E : Γ→Prop)
    (hf : ∀s∈samples choices M K,f s∈V)
    (hR : ∀ a∈choices,R a⊆M)
    (hL : ∀ a∈choices,∀ n∈R a,L a n⊆K)
    (hE : ∀ a∈choices,∀ n∈M,∀ k∈K,E (f (a,(n,k))) ↔ n∈R a ∧ k∈L a n) :
    (∑ b∈V,if E b then pushMass (samples choices M K)
        (fun _=>W/((choices.card:ℝ)*K.card)) f b else 0) =
      (∑ a∈choices,∑ n∈R a,W*(((L a n).card:ℝ)/K.card))/(choices.card:ℝ) := by
  rw [push_event _ _ _ _ _ hf]
  rw [nested_count choices M K R L (fun s=>E (f s)) (W/((choices.card:ℝ)*K.card)) hR hL hE]
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro a _
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro n _
  ring

end
end DotJac20261227.Eq1946SmallPushMass

