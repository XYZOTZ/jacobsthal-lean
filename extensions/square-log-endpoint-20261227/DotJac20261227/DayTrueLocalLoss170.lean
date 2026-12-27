import DotJac20261227.DayOuterModel170
import DotJac20261227.DayOuter1893

open Real Finset JacobsthalQueue.Cell
open scoped BigOperators
namespace DotJac20261227.DayTrueLocalLoss170
open DotJac20261227.DayOuter1893 DotJac20261227.DayOuterModel170
noncomputable section

def localDefect (Y : ℕ) (M E v κ : ℝ) (s low Q : Finset ℕ) (a : ℕ→ℤ) (R : StateRef) (e : Bool) :=
  let m := mass M s
  let refLo := C κ (kindF e) (R s Q e) (beta E v low)
  if e then max 0 (refLo-base Y s low a/m) else max 0 (base Y s low a/m-refLo)

def rawLoss (Y : ℕ) (M E v κ : ℝ) (s low Q : Finset ℕ) (a : ℕ→ℤ) (R : StateRef) (e : Bool) :=
  if e then max 0 (baseRef M E v κ low R s Q true-base Y s low a)
  else max 0 (base Y s low a-baseRef M E v κ low R s Q false)

theorem max0_mul {m : ℝ} (hm : 0≤ m) (x : ℝ) : max 0 (m*x)=m*max 0 x := by
  rcases le_total 0 x with h|h
  · rw [max_eq_right h,max_eq_right (mul_nonneg hm h)]
  · rw [max_eq_left h,max_eq_left (mul_nonpos_of_nonneg_of_nonpos hm h),mul_zero]

theorem mass_pos {M : ℝ} {s : Finset ℕ} (hM : 0< M) (hp : ∀ p∈ s,Nat.Prime p) : 0< mass M s := by
  apply div_pos hM
  apply Finset.prod_pos
  intro p hm
  exact_mod_cast (hp p hm).pos

/-- Exactly the positive part in (1893)/(1896) of the actual count. The
endpoint-independent unit M=YV(w₀) is separated from w_d=1/d only after
this equality; in particular a bound on a different row is not enough. -/
theorem actual_raw_loss (Y : ℕ) {M : ℝ} (E v κ : ℝ) {s : Finset ℕ} (low Q : Finset ℕ)
    (a : ℕ→ℤ) (R : StateRef) (e : Bool) (hM : 0< M) (hp : ∀ p∈ s,Nat.Prime p) :
    rawLoss Y M E v κ s low Q a R e =
      mass M s*localDefect Y M E v κ s low Q a R e := by
  have hm := mass_pos hM hp
  cases e
  · change max 0 (_-mass M s*_) = mass M s*max 0 (_/mass M s-_)
    rw [←max0_mul hm.le,mul_sub,mul_div_cancel₀ _ hm.ne']
  · change max 0 (mass M s*_-_) = mass M s*max 0 (_-_/mass M s)
    rw [←max0_mul hm.le,mul_sub,mul_div_cancel₀ _ hm.ne']

theorem normalized_actual_loss (Y : ℕ) {M : ℝ} (E v κ : ℝ) {s : Finset ℕ} (low Q : Finset ℕ)
    (a : ℕ→ℤ) (R : StateRef) (e : Bool) (hM : 0< M) (hp : ∀ p∈ s,Nat.Prime p) :
    rawLoss Y M E v κ s low Q a R e/M =
      (1/(∏ p∈ s,(p:ℝ)))*localDefect Y M E v κ s low Q a R e := by
  rw [actual_raw_loss Y E v κ low Q a R e hM hp]
  unfold mass
  field_simp [hM.ne']

end
end DotJac20261227.DayTrueLocalLoss170