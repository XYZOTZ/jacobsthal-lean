import DotJac20261227.DayInnerLossSum1912
import DotJac20261227.DayInnerGrid170
import DotJac20261227.DayInnerDefect1912

open Finset Real JacobsthalQueue.Cell
open scoped BigOperators
namespace DotJac20261227.DayLowDefectRoot1912
open DotJac20261227.DayPathFamilies170 DotJac20261227.DayFirstStop170
open DotJac20261227.DayOuterModel170 DotJac20261227.DayLossPartition170
open DotJac20261227.DayTrueLocalLoss170 DotJac20261227.DayInnerRelative170
open DotJac20261227.DayInnerPoint1912 DotJac20261227.DayOuter1893
open DotJac20261227.DayInnerSchedule170 DotJac20261227.DayScheduledOuter170
open DotJac20261227.DayCutoffs170 DotJac20261227.DayInnerShift1912
open DotJac20261227.DayInnerLossSum1912 DotJac20261227.Eq1906PinnedWeights
open OAI.Erdos970.NumberTheoryLean DerivativeWeights
noncomputable section
open Classical

/-- Rebased second-tree initial parameter. It evaluates to the true
unshifted log_w(Y/d) at the old selected set, not at an empty prefix. -/
def rebase (R' Γ : ℝ) (l : ℕ→ℝ) (s₀ : Finset ℕ) : ℝ := R'+∑ p∈s₀,(l p-Γ)

def innerScore (Y u₀ u₁ : ℕ) (s₀ : Finset ℕ) (A : ℕ→ℤ)
    (M E v κ R' Γ : ℝ) (l : ℕ→ℝ) (e₀ : Bool) : ℝ×ℝ :=
  let low := u₀.primesLE
  let all := outer u₀ u₁
  let R₀ := rebase R' Γ l s₀
  let R := param R₀ Γ l
  let r := ref M E v κ low R
  let b := baseRef M E v κ low R
  eval Y low A r b (fun _ _=>false) (keep R₀ Γ l) all.card s₀ all e₀

/-- Literal comparison of the outer defect and the *same* original
count, re-expanded at the inner cutoff. No comparison of two
independently approximated residue intervals enters here. -/
theorem outer_defect_from_inner_loss
    (Y u₀ u₁ : ℕ) (s₀ Q : Finset ℕ) (A : ℕ→ℤ)
    (M E v κ R' Γ : ℝ) (l : ℕ→ℝ) (e₀ : Bool) (R : StateRef)
    (hu : u₀≤u₁) (hM : 0<M) (hE : 0<E) (hv : 0<v)
    (hκ : 0≤κ) (hsel : ∀ p∈s₀,p.Prime) (hdis : Disjoint s₀ (outer u₀ u₁))
    (hb : 0<beta E v u₁.primesLE)
    (hr : cutoff e₀≤ R s₀ Q e₀/beta E v u₁.primesLE)
    (hr' : cutoff e₀≤ R'/beta E v u₁.primesLE)
    (cells : Cells E v Γ l u₀.primesLE (outer u₀ u₁)) :
    localDefect Y M E v κ s₀ u₁.primesLE Q A R e₀ ≤
      (innerScore Y u₀ u₁ s₀ A M E v κ R' Γ l e₀).2/mass M s₀+
      2*upperWeight*κ/(beta E v u₁.primesLE)^2*|R s₀ Q e₀-R'| := by
  have hdom : if e₀ then beta E v u₁.primesLE<R' else 0<R' := by
    cases e₀
    · change 99/100≤R'/beta E v u₁.primesLE at hr'
      change 0<R'
      have h := (le_div_iff₀ hb).mp hr'
      nlinarith only [h,hb]
    · change 199/100≤R'/beta E v u₁.primesLE at hr'
      change beta E v u₁.primesLE<R'
      have h := (le_div_iff₀ hb).mp hr'
      nlinarith only [h,hb]
  have hi := point_defect_le_inner_loss Y u₀ u₁ s₀ A M E v κ R' Γ l e₀
    hu hM hE hv hκ hsel hdis hdom cells
  change localDefect Y M E v κ s₀ u₁.primesLE (outer u₀ u₁) A (fun _ _ _=>R') e₀≤
    (innerScore Y u₀ u₁ s₀ A M E v κ R' Γ l e₀).2/mass M s₀ at hi
  have hs := localDefect_shift Y M E v κ s₀ u₁.primesLE Q A R (fun _ _ _=>R') e₀ hκ hb hr hr'
  have heq : localDefect Y M E v κ s₀ u₁.primesLE Q A (fun _ _ _=>R') e₀ =
      localDefect Y M E v κ s₀ u₁.primesLE (outer u₀ u₁) A (fun _ _ _=>R') e₀ := rfl
  rw [heq] at hs
  exact hs.trans (add_le_add_left hi _)

/-- The actual uniform outer small-radius estimate (1897) follows from
the real inner-score budget and the explicit root tracking error. -/
theorem outer_defect_from_inner_budget
    (Y u₀ u₁ : ℕ) (s₀ Q : Finset ℕ) (A : ℕ→ℤ)
    (M E v κ R' Γ D L J : ℝ) (l : ℕ→ℝ) (e₀ : Bool) (R : StateRef)
    (hu : u₀≤u₁) (hM : 0<M) (hE : 0<E) (hv : 1≤v)
    (hκ : 0≤κ) (hκ' : κ≤2) (hD : 0<D) (hsel : ∀ p∈s₀,p.Prime)
    (hdis : Disjoint s₀ (outer u₀ u₁))
    (hb : D/2≤beta E v u₁.primesLE)
    (hr : cutoff e₀≤ R s₀ Q e₀/beta E v u₁.primesLE)
    (hr' : cutoff e₀≤ R'/beta E v u₁.primesLE)
    (hgap : |R s₀ Q e₀-R'|≤L*v)
    (cells : Cells E v Γ l u₀.primesLE (outer u₀ u₁))
    (hbudget : (innerScore Y u₀ u₁ s₀ A M E v κ R' Γ l e₀).2/mass M s₀≤J*v^15/D^2) :
    localDefect Y M E v κ s₀ u₁.primesLE Q A R e₀ ≤ (J+16*upperWeight*L)*v^15/D^2 := by
  have hi := outer_defect_from_inner_loss Y u₀ u₁ s₀ Q A M E v κ R' Γ l e₀ R
    hu hM hE (by linarith) hκ hsel hdis (by linarith) hr hr' cells
  have hshift := actual_shift_scalar upperWeight_nonneg hκ hκ' hD hv hb hgap
  exact hi.trans (by
    calc
      _≤J*v^15/D^2+(16*upperWeight*L)*v^15/D^2 := add_le_add hbudget hshift
      _=_ := by ring)
end
end DotJac20261227.DayLowDefectRoot1912