import DotJac20261227.Eq1916BinTransfer

namespace DotJac20261227.Eq1916LabelFlow
open Finset
open scoped BigOperators
noncomputable section

/-- Continuous radius after selecting the actual exponent in every previous bin. -/
def radius {ι : Type*} (J : Finset ι) (root shift : ℝ) (x : ι → ℝ) :=
  root+shift-∑ j∈J, x j
/-- The original discrete radius uses the representative exponent diminished
by Gamma, not the true exponent of the chosen prime. -/
def labelRadius {ι : Type*} (J : Finset ι) (root Γ : ℝ) (a : ι → ℝ) :=
  root-∑ j∈J, (a j-Γ)

theorem prefix_sandwich {ι : Type*} (J : Finset ι) (root shift Γ h : ℝ)
    (a x : ι → ℝ) (hΓ : 0≤Γ)
    (hpt : ∀ j∈J, a j≤x j ∧ x j≤a j+h) :
    shift-(J.card:ℝ)*(Γ+h) ≤ radius J root shift x-labelRadius J root Γ a ∧
    radius J root shift x-labelRadius J root Γ a≤shift := by
  classical
  have he : radius J root shift x-labelRadius J root Γ a =
      shift-∑ j∈J, (x j-(a j-Γ)) := by
    simp [radius,labelRadius,Finset.sum_sub_distrib]
    ring
  rw [he]
  have h0 : 0≤∑ j∈J, (x j-(a j-Γ)) :=
    Finset.sum_nonneg (fun j hj => by linarith [(hpt j hj).1])
  have hb : (∑ j∈J, (x j-(a j-Γ))) ≤ ∑ _j∈J, (Γ+h) :=
    Finset.sum_le_sum (fun j hj => by linarith [(hpt j hj).2])
  simp only [Finset.sum_const,nsmul_eq_mul] at hb
  constructor <;> linarith

/-- The one admissibility check that is not automatic from ordering:
the original odd-to-even cut uses a half-Gamma allowance; the shift in
(1910) pays for it and for the width of the current exponent bin. -/
theorem odd_admission {ι : Type*} (J : Finset ι) (root shift Γ h A X : ℝ)
    (a x : ι → ℝ) (hΓ : 0≤Γ)
    (hpt : ∀ j∈J, a j≤x j ∧ x j≤a j+h) (hX : X≤A+h)
    (hsafe : (J.card:ℝ)*(Γ+h)+3*h+Γ/2≤shift)
    (hkeep : 3*A-Γ/2≤labelRadius J root Γ a) :
    3*X≤radius J root shift x := by
  have hlow := (prefix_sandwich J root shift Γ h a x hΓ hpt).1
  linarith

/-- Apply the original (not post-selected) label update to a genuinely marked
continuous prefix. No unknown gap-error premise is inserted: the finite-horizon
budget is checked through the accumulated actual representative errors. -/
theorem genuine_to_discrete_label {ι : Type*} (J : Finset ι) (root shift Γ h : ℝ)
    (a x : ι → ℝ) (j : ι) (hj : j∈J) (hΓ : 0≤Γ)
    (hpt : ∀ i∈J, a i≤x i ∧ x i≤a i+h)
    (hsafe : (J.card:ℝ)*(Γ+h) ≤ shift) (hscale : shift≤x j/100)
    (hwidth : h≤x j/100) {b₀ b₁ : ℝ} (hb : 0<b₀)
    (hx₀ : 2*b₀≤x j) (hx₁ : x j≤b₁/2)
    (hl : 209/100 ≤ radius J root shift x/x j)
    (hu : radius J root shift x/x j ≤ 213/100) :
    b₀≤a j ∧ a j≤b₁ ∧ 206/100≤labelRadius J root Γ a/a j ∧
      labelRadius J root Γ a/a j≤216/100 := by
  have hh := prefix_sandwich J root shift Γ h a x hΓ hpt
  exact Eq1916BinTransfer.mark_to_label hb hx₀ hx₁ hl hu (hpt j hj).1
    (by linarith [(hpt j hj).2]) (by linarith [hh.1]) (hh.2.trans hscale)

end
end DotJac20261227.Eq1916LabelFlow