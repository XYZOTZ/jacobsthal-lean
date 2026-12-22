import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import FiniteSurvivor
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset
open scoped BigOperators
namespace JacobsthalQueue.Sampling
noncomputable section
variable {P : Type*} [Fintype P] [DecidableEq P]
theorem tuple_kernel_sum (m : ℕ) (g : P→P→ℝ) :
    (∑ x : Fin m→P,∑ y : Fin m→P,∏ j,g (x j) (y j)) = (∑ s : P,∑ t : P,g s t)^m := by
  classical
  have hy (x : Fin m→P) : (∑ y : Fin m→P,∏ j,g (x j) (y j)) =
      ∏ j,∑ t : P,g (x j) t := (Fintype.prod_sum (fun j t => g (x j) t)).symm
  simp_rw [hy]
  rw [←Fintype.prod_sum (fun (_ : Fin m) (s : P) => ∑ t : P,g s t)]
  simp

def pairK (w Δ : P→ℝ) (s t : P) : ℝ := w s*w t*(if s=t then Δ s else 1)
def W (w : P→ℝ) := ∑ t,w t
def V (w Δ : P→ℝ) := ∑ t,(w t)^2*(Δ t-1)

theorem pair_sums (w Δ : P→ℝ) :
    (∑ s,∑ t,w s*w t)=(W w)^2 ∧ (∑ s,∑ t,pairK w Δ s t)=(W w)^2+V w Δ := by
  classical
  have h1 : (∑ s,∑ t,w s*w t)=(W w)^2 := by
    simp only [←Finset.mul_sum,←Finset.sum_mul,W,pow_two]
  have eq (s t : P) : pairK w Δ s t = w s*w t+(if t=s then (w s)^2*(Δ s-1) else 0) := by
    by_cases h : s=t
    · subst t;simp [pairK];ring
    · simp [pairK,h,Ne.symm h]
  refine ⟨h1,?_⟩
  simp_rw [eq,Finset.sum_add_distrib]
  simp [h1,V]

/-- An arbitrary admissible family of paths has variance bounded by the
ambient product family. Computed exactly on the product space, the excess
is one binomial difference, not an unspecified sum over overlap patterns. -/
theorem row_covariance_bound {m : ℕ} (rows : Finset (Fin m→P)) (w Δ : P→ℝ)
    (hw : ∀ t,0≤w t) (hΔ : ∀ t,1≤Δ t) :
    (∑ x∈rows,∑ y∈rows, ((∏ j,pairK w Δ (x j) (y j))-(∏ j,w (x j)*w (y j)))) ≤
      ((W w)^2+V w Δ)^m-((W w)^2)^m := by
  classical
  let c (x y : Fin m→P) := (∏ j,pairK w Δ (x j) (y j))-(∏ j,w (x j)*w (y j))
  have pos (x y : Fin m→P) : 0≤c x y := by
    apply sub_nonneg.mpr; apply Finset.prod_le_prod₀
    · intro j _;exact mul_nonneg (hw _) (hw _)
    · intro j _;unfold pairK
      apply le_mul_of_one_le_right (mul_nonneg (hw _) (hw _))
      split_ifs <;> first | apply hΔ | exact le_rfl
  have le (x : Fin m→P) : (∑ y∈rows,c x y)≤∑ y,c x y :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => pos x y
  calc
    _ = ∑ x∈rows,∑ y∈rows,c x y := rfl
    _ ≤ ∑ x∈rows,∑ y,c x y := Finset.sum_le_sum (fun x _ => le x)
    _ ≤ ∑ x,∑ y,c x y := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ => Finset.sum_nonneg fun y _ => pos x y)
    _ = _ := by
      simp only [c,Finset.sum_sub_distrib]
      rw [tuple_kernel_sum m (pairK w Δ),tuple_kernel_sum m (fun s t => w s*w t),
        (pair_sums w Δ).1,(pair_sums w Δ).2]

theorem difference_bound {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (m : ℕ) :
    (a+b)^(m+1)-a^(m+1)≤(m+1:ℕ)*b*(a+b)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := mul_le_mul_of_nonneg_left ih (add_nonneg ha hb)
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha (le_add_of_nonneg_right hb) (m+1)) hb
    have e1 : (a+b)^(m+2)-a^(m+2)=(a+b)*((a+b)^(m+1)-a^(m+1))+b*a^(m+1) := by
      rw [pow_succ (a+b) (m+1),pow_succ a (m+1)];ring
    rw [e1]
    push_cast at *
    nlinarith only [h1,h2,show (a+b)*(((m:ℝ)+1)*b*(a+b)^m)+b*(a+b)^(m+1) =
      ((m:ℝ)+1+1)*b*(a+b)^(m+1) by rw [pow_succ];ring]
end
end JacobsthalQueue.Sampling
