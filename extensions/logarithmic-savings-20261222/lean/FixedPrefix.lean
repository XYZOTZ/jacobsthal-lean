import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! §158.3, (1759). The test for retaining a step, not the desired bound,
is what gets recorded by the inductive predicate. Every prefix inherits
the budget; no sieve, approximation, random sampling or monotonicity of
the unknown solution is used. -/
open Real Set
namespace JacobsthalQueue.Prefix
noncomputable section

def Retained : Bool → ℝ → ℝ → List ℝ → Prop
  | _, _, _, [] => True
  | odd, r, b, x::xs => 1≤x ∧ x≤b ∧ (odd=true → 3*x≤r) ∧
      Retained (!odd) (r-x+1) x xs

def Spent : List ℝ → ℝ
  | [] => 0
  | x::xs => (x-1) + Spent xs

def Good (odd : Bool) (r b : ℝ) : Prop := 2≤r ∧ if odd then b≤r else 2*b≤r

theorem next_good {i : Bool} {r b x : ℝ} (h : Good i r b) (hx : 1≤x)
    (hb : x≤b) (gate : i=true → 3*x≤r) : Good (!i) (r-x+1) x := by
  cases i
  · have hh : 2*b≤r := h.2
    exact ⟨by linarith,by change x≤r-x+1; linarith⟩
  · have hh := gate rfl
    exact ⟨by linarith,by change 2*x≤r-x+1; linarith⟩

theorem retained_prefix {i : Bool} {r b : ℝ} {xs ys : List ℝ}
    (h : Retained i r b (xs++ys)) : Retained i r b xs := by
  induction xs generalizing i r b with
  | nil => trivial
  | cons x xs ih => exact ⟨h.1,h.2.1,h.2.2.1,ih h.2.2.2⟩

theorem budget {i : Bool} {r b : ℝ} {xs : List ℝ}
    (hg : Good i r b) (h : Retained i r b xs) : Spent xs ≤ r-2 := by
  induction xs generalizing i r b with
  | nil => exact sub_nonneg.mpr hg.1
  | cons x xs ih =>
    have ht := ih (next_good hg h.1 h.2.1 h.2.2.1) h.2.2.2
    change (x-1)+Spent xs ≤ r-2
    linarith

theorem product_spent {w : ℝ} (hw : 0<w) (xs : List ℝ) :
    (xs.map (fun x => w^x / w)).prod = w^(Spent xs) := by
  induction xs with
  | nil => simp [Spent]
  | cons x xs ih =>
    simp only [List.map_cons,List.prod_cons,Spent,ih]
    rw [Real.rpow_add hw,Real.rpow_sub hw,Real.rpow_one]

/-- Includes every initial segment of a retained trajectory. At exponent
x=log_w(t) the product factors are exactly t/w. -/
theorem product_prefix {i : Bool} {b a J w : ℝ} {xs ys : List ℝ}
    (hw : 1<w) (hJ : 0<J) (hg : Good i (logb w J+2-a) b)
    (h : Retained i (logb w J+2-a) b (xs++ys)) :
    (xs.map (fun x => w^x /w)).prod ≤ J /w^a := by
  have hw0 := zero_lt_one.trans hw
  have hh := budget hg (retained_prefix h)
  rw [product_spent hw0]
  have hh' : Spent xs ≤ logb w J-a := by linarith
  calc
    w ^ Spent xs ≤ w^(logb w J-a) := Real.rpow_le_rpow_of_exponent_le hw.le hh'
    _ = _ := by rw [Real.rpow_sub hw0,Real.rpow_logb hw0 hw.ne' hJ]
end
end JacobsthalQueue.Prefix
