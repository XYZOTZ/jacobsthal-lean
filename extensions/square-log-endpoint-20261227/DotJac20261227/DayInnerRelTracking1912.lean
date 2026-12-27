import DotJac20261227.DayScheduledOuter170
import DotJac20261227.CloudWholeTracking170

open Real Finset
open scoped BigOperators
namespace DotJac20261227.DayInnerRelTracking1912
open DotJac20261227.DayScheduledOuter170 DotJac20261227.CloudWholeTracking170
noncomputable section
open Classical

/-- Rebase the parameter at a real log-index length while retaining
the already-selected outer primes in the *same* count. -/
theorem rebase_param (R' Γ : ℝ) (l : ℕ→ℝ) {s₀ s : Finset ℕ} (hsub : s₀⊆ s)
    (Q : Finset ℕ) (e : Bool) :
    param (R'+∑ p∈ s₀,(l p-Γ)) Γ l s Q e =
      R'-∑ p∈ s\s₀,(l p-Γ) := by
  have h : (∑ p∈ s\s₀,(l p-Γ))+(∑ p∈ s₀,(l p-Γ))=∑ p∈ s,(l p-Γ) := sum_sdiff hsub
  unfold param
  linarith only [h]

/-- Exact real AP interval identity; no rounded interval or alternate
residue sequence is introduced when entering the inner recursion. -/
theorem relative_real_length (Y : ℝ) {s₀ s : Finset ℕ} (hsub : s₀⊆ s) :
    (Y/(∏ p∈ s₀,(p:ℝ)))/(∏ p∈ s\s₀,(p:ℝ))=Y/(∏ p∈ s,(p:ℝ)) := by
  have hp : (∏ p∈ s₀,(p:ℝ))*(∏ p∈ s\s₀,(p:ℝ))=∏ p∈ s,(p:ℝ) := by
    calc
      _ = (∏ p∈ s\s₀,(p:ℝ))*(∏ p∈ s₀,(p:ℝ)) := mul_comm _ _
      _ = _ := prod_sdiff hsub
  rw [div_div,hp]

/-- Tracking from the actual prior AP length J₀=Y/d₀, increment zero.
The bound is uniform in the full inner depth, not restricted to short
paths of length ≤100v. -/
theorem actual_relative_tracking (Y w : ℝ) (l : ℕ→ℝ)
    (s₀ s Q : Finset ℕ) (e : Bool) (hsub : s₀⊆ s)
    (hw : 1000≤ w) (hv : 1≤ log w) (hY : 0< Y)
    (hpos : ∀p∈ s,0< p)
    (hlabel : ∀p∈ s\s₀,1≤ l p)
    (hlo : ∀p∈ s\s₀,log w*l p≤ log (p:ℝ))
    (hhi : ∀p∈ s\s₀,log (p:ℝ)≤ log w*l p+1/w^20) :
    let J₀ := Y/(∏ p∈ s₀,(p:ℝ))
    let R' := log J₀/log w
    let R₀ := R'+∑ p∈ s₀,(l p-1/w^10)
    R'≤3*w → 0≤ param R₀ (1/w^10) l s Q e →
    |param R₀ (1/w^10) l s Q e-log (Y/(∏ p∈ s,(p:ℝ)))/log w|≤1 := by
  dsimp only
  let J₀ := Y/(∏ p∈ s₀,(p:ℝ))
  let R' := log J₀/log w
  let R₀ := R'+∑ p∈ s₀,(l p-1/w^10)
  intro hroot hR
  have hJ₀ : 0< J₀ := div_pos hY (prod_pos fun p hp=> by exact_mod_cast hpos p (hsub hp))
  have hpar :
      realParameter (s\s₀) l w J₀ 0 = param R₀ (1/w^10) l s Q e := by
    rw [show R₀=R'+∑p∈ s₀,(l p-1/w^10) from rfl,rebase_param R' _ _ hsub]
    unfold realParameter R'
    ring
  have h := tracking_whole_tree (s\s₀) l w J₀ 0 hw hv hJ₀
    (by simpa only [add_zero,R'] using hroot)
    (by rw [hpar]; exact hR)
    (fun p hp=> hpos p (mem_sdiff.mp hp).1) hlabel hlo hhi
  rw [hpar,add_zero,Nat.cast_prod] at h
  change |param R₀ (1/w^10) l s Q e-log ((Y/(∏ p∈ s₀,(p:ℝ)))/(∏ p∈ s\s₀,(p:ℝ)))/log w|≤1 at h
  rw [relative_real_length Y hsub] at h
  exact h

#print axioms rebase_param
#print axioms relative_real_length
#print axioms actual_relative_tracking
end
end DotJac20261227.DayInnerRelTracking1912
