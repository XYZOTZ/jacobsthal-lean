import WeightedShift
import SmoothFlow
open Real Set MeasureTheory Filter
namespace JacobsthalQueue.Fixed
open Flow
noncomputable section

/-- The actual moving-boundary area (1754), not an unspecified primitive
chosen to have the desired derivative. L and U are the reference sieves. -/
def weightE (r b : ℝ) := r^2/b-2*r
def weightO (r b : ℝ) := r^2/b-2*r+b
def Area (F : Pair) (L U : ℝ→ℝ) (b : ℝ) :=
    (∫ r in Ioi (2*b), weightE r b * (F false r b-L (r/b)/b)) +
     ∫ r in Ioi b,weightO r b * (U (r/b)/b-F true r b)

theorem true_initial {F : Pair} {D : ℝ} (hD : 1≤D)
    (fixed : ∀ i r x, x∈Icc 1 D → F i r x=step F i r x) (L U : ℝ→ℝ)
    (literal : (∫ x in Ioi 1,(x^2-1)*(1-L (x+1))) -
      (∫ x in Ioi 0,x^2*(1-U (x+1)))=8/3) :
    Area F L U 1=8/3 := by
  have hi (i : Bool) (r : ℝ) : F i r 1=1 := by
    rw [fixed _ _ _ ⟨le_rfl,hD⟩]; simp [step]
  let g (r : ℝ) := weightE r 1 * (F false r 1-L r)
  let h (r : ℝ) := weightO r 1 * (U r-F true r 1)
  have h₁ : (∫ x in Ioi 1,g (x+1))=∫ x in Ioi 1,(x^2-1)*(1-L (x+1)) := by
    apply integral_congr_ae; exact Eventually.of_forall fun x => by simp only [g,weightE,hi,div_one]; ring
  have h₂ : (∫ x in Ioi 0,h (x+1)) = -(∫ x in Ioi 0,x^2*(1-U (x+1))) := by
    rw [←integral_neg]; apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp only [h,weightO,hi,div_one]; ring
  have he := shift_one g 1
  have ho := shift_one h 0
  norm_num at he ho
  unfold Area; simp only [mul_one,div_one]
  change (∫ r in Ioi 2,g r)+(∫ r in Ioi 1,h r)=_
  rw [←he,←ho,h₁,h₂,←sub_eq_add_neg]
  exact literal

end
end JacobsthalQueue.Fixed