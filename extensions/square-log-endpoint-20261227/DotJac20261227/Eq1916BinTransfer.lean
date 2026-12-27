import DotJac20261227.Eq1916PhysicalWindow
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace DotJac20261227.Eq1916BinTransfer
open Finset
open scoped BigOperators
noncomputable section

/-- The genuine mark has slack on both coordinates. For the representative y
and discrete radius R we allow both actual errors to be as large as x/100. -/
theorem mark_to_label {x y r R b₀ b₁ : ℝ}
    (hb₀ : 0<b₀) (hx0 : 2*b₀ ≤ x) (hx1 : x ≤ b₁/2)
    (hl : 209/100 ≤ r/x) (hu : r/x ≤ 213/100)
    (hy : y≤x) (hxy : x-y≤x/100) (hR : R≤r) (hrR : r-R≤x/100) :
    b₀≤y ∧ y≤b₁ ∧ 206/100≤R/y ∧ R/y≤216/100 := by
  have hx : 0<x := by linarith
  have hy0 : 0<y := by linarith
  have h1 := (le_div_iff₀ hx).mp hl
  have h2 := (div_le_iff₀ hx).mp hu
  refine ⟨by linarith,by linarith,(le_div_iff₀ hy0).mpr ?_,(div_le_iff₀ hy0).mpr ?_⟩ <;> linarith

/-- A left-open, right-closed actual finite prime cell. -/
def primeCell (L U : ℕ) := (Finset.Ioc L U).filter Nat.Prime

def atoms {n : ℕ} (bins : Fin n → Finset ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset bins

/-- The actual reciprocal of the selected product, summed over prime tuples. -/
def boxMass {n : ℕ} (bins : Fin n → Finset ℕ) : ℝ :=
  ∑ f ∈ atoms bins, 1/((∏ i, f i : ℕ) : ℝ)

theorem boxMass_factor {n : ℕ} (bins : Fin n → Finset ℕ) :
    boxMass bins = ∏ i, ∑ p ∈ bins i, (1/(p:ℝ)) := by
  classical
  rw [Finset.prod_univ_sum]
  simp [boxMass,atoms,one_div]

theorem atoms_disjoint {n : ℕ} (P Q : Fin n → Finset ℕ)
    {j : Fin n} (hd : Disjoint (P j) (Q j)) : Disjoint (atoms P) (atoms Q) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact Finset.disjoint_left.mp hd (Fintype.mem_piFinset.mp hx j) (Fintype.mem_piFinset.mp hy j)

/-- Membership of one differing disjoint coordinate is enough. Thus a family
of original label boxes is a *disjoint union* of actual prime tuples, and its
reciprocal weight counts each actual selection just once. -/
theorem selected_mass_eq {A : Type*} [DecidableEq A] {n : ℕ} (labels : Finset A)
    (bins : A → Fin n → Finset ℕ)
    (hd : ∀ u∈labels, ∀ v∈labels, u≠v → ∃ j, Disjoint (bins u j) (bins v j)) :
    (∑ f ∈ labels.biUnion (fun u => atoms (bins u)), 1/((∏ i, f i : ℕ):ℝ)) =
    ∑ u ∈ labels, boxMass (bins u) := by
  classical
  apply Finset.sum_biUnion
  intro u hu v hv huv
  obtain ⟨j,hj⟩ := hd u hu v hv huv
  exact atoms_disjoint _ _ hj

/-- Exact propagation of a one-cell upper relative error through all positions
in a real prime box. The hypothesis is precisely the one-dimensional (1908)
input, not a path-distribution or event-independence assumption. -/
theorem boxMass_relative {n : ℕ} (bins : Fin n → Finset ℕ) (I : Fin n → ℝ) {ε : ℝ}
    (_hε : 0≤ε) (_hI : ∀ i, 0≤I i)
    (hcell : ∀ i, (∑ p∈bins i, 1/(p:ℝ)) ≤ (1+ε)*I i) :
    boxMass bins ≤ (1+ε)^n * ∏ i, I i := by
  rw [boxMass_factor]
  calc
    _ ≤ ∏ i, (1+ε)*I i := Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hcell i)
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

/-- Uniform bound for any selected family, with only a *single* length error
factor even when the number of admissible labels is very large. -/
theorem selected_mass_le {A : Type*} [DecidableEq A] {n : ℕ} (labels : Finset A)
    (bins : A → Fin n → Finset ℕ) (I : A → Fin n → ℝ) {ε : ℝ}
    (hd : ∀ u∈labels, ∀ v∈labels, u≠v → ∃ j, Disjoint (bins u j) (bins v j))
    (hε : 0≤ε) (hI : ∀ u∈labels, ∀ i, 0≤I u i)
    (hcell : ∀ u∈labels, ∀ i, (∑ p ∈ bins u i, 1/(p:ℝ)) ≤ (1+ε)*I u i) :
    (∑ f ∈ labels.biUnion (fun u => atoms (bins u)), 1/((∏ i, f i : ℕ):ℝ)) ≤
    (1+ε)^n * ∑ u∈labels, ∏ i, I u i := by
  rw [selected_mass_eq labels bins hd, Finset.mul_sum]
  exact Finset.sum_le_sum (fun u hu => boxMass_relative _ _ hε (hI u hu) (hcell u hu))

end
end DotJac20261227.Eq1916BinTransfer
