import InitialArea
import AreaGain
open Real Set MeasureTheory Filter
namespace JacobsthalQueue.Fixed
open Flow
noncomputable section

theorem shift_real (g : ℝ→ℝ) (a c : ℝ) :
    (∫ x in Ioi a,g (x+c)) = ∫ x in Ioi (a+c),g x := by
  rw [←integral_indicator measurableSet_Ioi,←integral_indicator measurableSet_Ioi]
  have hh : (Ioi a).indicator (fun x => g (x+c)) =
      fun x => (Ioi (a+c)).indicator g (x+c) := by
    funext x; by_cases hx : a<x
    · simp [indicator_of_mem,mem_Ioi,hx,add_lt_add_right hx c]
    · simp [indicator_of_notMem,mem_Ioi,hx]
  rw [hh,integral_add_right_eq_self]

def massW (b x : ℝ) := x^2/b^2
def dWeightE (Q : Pair) (l : ℝ→ℝ) (b r : ℝ) :=
  -massW b r*(Q false r b-l r)
def dWeightO (Q : Pair) (u : ℝ→ℝ) (b r : ℝ) :=
  -(wt b r)*(u r-Q true r b)
def dSourceE (Q : Pair) (u : ℝ→ℝ) (b r : ℝ) :=
  (weightE r b/b)*(u (r-b)-Q true (r-b+1) b)
def dSourceO (Q : Pair) (l : ℝ→ℝ) (b r : ℝ) :=
  (weightO r b/b)*(max (Q false (r-b+1) b) 0-l (r-b))
def fourAreas (Q : Pair) (l u : ℝ→ℝ) (b : ℝ) :=
    (∫ r in Ioi (2*b),dWeightE Q l b r) + (∫ r in Ioi (2*b),dSourceE Q u b r)
    + (∫ r in Ioi b,dWeightO Q u b r) + (∫ r in Ioi (3*b),dSourceO Q l b r)

/-- Cancellation in the moving-area derivative. The translation of the
two SOURCE half-lines is exact. Only differences with decaying tails are
ever integrated separately; individual reference profiles need not be integrable. -/
theorem cancel_four {Q : Pair} {l u : ℝ→ℝ} {b : ℝ} (hb : 0<b)
    (he : IntegrableOn (dWeightE Q l b) (Ioi (2*b)))
    (ho : IntegrableOn (dWeightO Q u b) (Ioi b))
    (hse : IntegrableOn (fun x => dSourceE Q u b (x+b)) (Ioi b))
    (hso : IntegrableOn (fun x => dSourceO Q l b (x+b)) (Ioi (2*b))) :
    fourAreas Q l u b=OddArea Q b+EvenArea Q b := by
  have se := shift_real (dSourceE Q u b) b b
  have so := shift_real (dSourceO Q l b) (2*b) b
  rw [show b+b=2*b by ring] at se
  rw [show 2*b+b=3*b by ring] at so
  have W₁ (x:ℝ) : weightE (x+b) b/b = wt b x := by
    unfold weightE wt; field_simp [hb.ne']; ring
  have W₂ (x:ℝ) : weightO (x+b) b/b = massW b x := by
    unfold weightO massW; field_simp [hb.ne']; ring
  have E : (∫ r in Ioi (2*b),dWeightE Q l b r) +
      (∫ x in Ioi (2*b),dSourceO Q l b (x+b)) = EvenArea Q b := by
    rw [←integral_add he hso]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [dWeightE,dSourceO,W₂,add_sub_cancel_right,massW]; ring
  have O : (∫ r in Ioi b,dWeightO Q u b r) +
      (∫ x in Ioi b,dSourceE Q u b (x+b)) = OddArea Q b := by
    rw [←integral_add ho hse]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [dWeightO,dSourceE,W₁,add_sub_cancel_right]; ring
  unfold fourAreas
  rw [←se,←so,←E,←O]; ring

end
end JacobsthalQueue.Fixed