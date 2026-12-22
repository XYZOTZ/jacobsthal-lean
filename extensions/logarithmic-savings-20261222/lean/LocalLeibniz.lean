import AreaCancellation
import ErrorDerivative
open Real Set MeasureTheory Filter Topology
namespace JacobsthalQueue.Fixed
open Flow
noncomputable section

def cutE (Q : Pair) (L : ℝ→ℝ) (r b : ℝ) :=
  if 2*b<r then weightE r b*(Q false r b-L (r/b)/b) else 0
def cutO (Q : Pair) (U : ℝ→ℝ) (r b : ℝ) :=
  if b<r then weightO r b*(U (r/b)/b-Q true r b) else 0
def derivE (Q : Pair) (L U : ℝ→ℝ) (r b : ℝ) :=
  if 2*b<r then dWeightE Q (fun x => L (x/b)/b) b r+dSourceE Q (fun x => U (x/b)/b) b r else 0
def derivO (Q : Pair) (L U : ℝ→ℝ) (r b : ℝ) :=
  (if b<r then dWeightO Q (fun x => U (x/b)/b) b r else 0) +
  if 3*b<r then dSourceO Q (fun x => L (x/b)/b) b r else 0

def RefODE (L U : ℝ→ℝ) := (∀ s,2<s → HasDerivAt (fun x => x*L x) (U (s-1)) s) ∧
    (∀ s,3<s → HasDerivAt (fun x => x*U x) (L (s-1)) s) ∧
    (∀ s,1<s → s<3 → HasDerivAt (fun x => x*U x) 0 s)

theorem weights_der (r : ℝ) {b : ℝ} (hb : 0<b) :
    HasDerivAt (weightE r) (-massW b r) b ∧ HasDerivAt (weightO r) (-wt b r) b := by
  have h := (hasDerivAt_const b (r^2)).fun_div (hasDerivAt_id b) hb.ne'
  have hE : HasDerivAt (weightE r) (-massW b r) b := by
    convert h.sub_const (2*r) using 1
    · funext x; rfl
    · simp [massW,id_eq,neg_div]
  refine ⟨hE,?_⟩
  convert hE.fun_add (hasDerivAt_id b) using 1
  · funext x; rfl
  · simp [wt,massW]; ring

theorem deriv_cutE {Q : Pair} {D r b : ℝ} (L U : ℝ→ℝ) (hODE : RefODE L U) (hf : PairCont Q)
    (fix : ∀ i r x, x∈Icc 1 D → Q i r x=step Q i r x)
    (hb : b∈Ioo 1 D) (hn : 2*b≠r) : HasDerivAt (cutE Q L r) (derivE Q L U r b) b := by
  have hb0 : 0<b := by linarith [hb.1]
  rcases lt_or_gt_of_ne hn with h|h
  · have he := even_error_der L U hf fix hb h (hODE.1 _ ((lt_div_iff₀ hb0).mpr h))
    have hp := (weights_der r hb0).1.fun_mul he
    have ev : cutE Q L r =ᶠ[𝓝 b] fun y => weightE r y*(Q false r y-L (r/y)/y) := by
      filter_upwards [Iio_mem_nhds (show b<r/2 by linarith)] with y hy
      simp [cutE,show 2*y<r by linarith [show y<r/2 from hy]]
    convert hp.congr_of_eventuallyEq ev using 1 <;> simp [derivE,h,dWeightE,dSourceE] <;> ring
  · simp only [derivE,not_lt.mpr h.le,ite_false]
    apply (hasDerivAt_const b 0).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (show r/2<b by linarith)] with y hy
    simp [cutE,show ¬2*y<r by linarith [show r/2<y from hy]]

theorem deriv_cutO {Q : Pair} {D r b : ℝ} (L U : ℝ→ℝ) (hODE : RefODE L U) (hf : PairCont Q)
    (fix : ∀ i r x, x∈Icc 1 D → Q i r x=step Q i r x)
    (hb : b∈Ioo 1 D) (hn : b≠r) (ht : 3*b≠r) : HasDerivAt (cutO Q U r) (derivO Q L U r b) b := by
  have hb0 : 0<b := by linarith [hb.1]
  rcases lt_or_gt_of_ne hn with h|h
  · have ev : cutO Q U r =ᶠ[𝓝 b] fun y => weightO r y*(U (r/y)/y-Q true r y) := by
      filter_upwards [Iio_mem_nhds h] with y hy
      simp [cutO,show y<r from hy]
    rcases lt_or_gt_of_ne ht with h3|h3
    · have he := odd_error_der_inside L U hf fix hb h3 (hODE.2.1 _ ((lt_div_iff₀ hb0).mpr h3))
      have hp := (weights_der r hb0).2.fun_mul he
      convert hp.congr_of_eventuallyEq ev using 1 <;> simp [derivO,h,h3,dWeightO,dSourceO] <;> ring
    · have he := odd_error_der_outside U fix hb h h3 (hODE.2.2 _
        ((lt_div_iff₀ hb0).mpr (by simpa using h)) ((div_lt_iff₀ hb0).mpr h3))
      have hp := (weights_der r hb0).2.fun_mul he
      convert hp.congr_of_eventuallyEq ev using 1 <;> simp [derivO,h,not_lt.mpr h3.le,dWeightO] <;> ring
  · simp only [derivO,not_lt.mpr h.le,show ¬3*b<r by linarith,ite_false,add_zero]
    apply (hasDerivAt_const b 0).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y hy
    simp [cutO,not_lt.mpr (show r≤y from hy.le)]
end
end JacobsthalQueue.Fixed