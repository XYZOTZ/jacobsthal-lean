import DotJac20261227.DayInnerSchedule170
import DotJac20261227.DayTrueLocalLoss170
import DotJac20261227.DayPathSums170
import DotJac20261227.DayLossPartition170

open Finset Real JacobsthalQueue.Cell
open scoped BigOperators
namespace DotJac20261227.DayInnerPoint1912
open DotJac20261227.DayInnerSchedule170 DotJac20261227.DayScheduledOuter170
open DotJac20261227.DayOuterModel170 DotJac20261227.DayOuter1893
open DotJac20261227.DayTrueLocalLoss170 DotJac20261227.DayFirstStop170
open DotJac20261227.DayCutoffs170 DotJac20261227.DayPathFamilies170 DotJac20261227.DayPathSums170
open DotJac20261227.DayLossPartition170
noncomputable section
open Classical

/-- Re-sieve the true original integer interval at the smaller cutoff; at
the inner root this counts exactly A_d, including its original hit
constraints. This avoids inserting a new approximate CRT count. -/
theorem node_inner_is_base (Y : ℕ) (s A₀ A₁ : Finset ℕ) (a : ℕ→ℤ) :
    node Y s A₀ A₁ a=base Y s (A₀∪A₁) a := by
  have heq : JacobsthalQueue.ExactOuterTree.actualNode Y s A₀ A₁ a=
      JacobsthalQueue.ExactOuterTree.actualBase Y s (A₀∪A₁) a := by
    ext j
    simp only [JacobsthalQueue.ExactOuterTree.actualNode,JacobsthalQueue.ExactOuterTree.actualBase,
      JacobsthalQueue.ExactOuterTree.noHit,mem_filter]
    constructor
    · rintro ⟨⟨hj,hS,hA⟩,hB⟩
      refine ⟨hj,hS,?_⟩
      intro p hp
      rcases mem_union.mp hp with h|h
      · exact hA p h
      · exact hB p h
    · rintro ⟨hj,hS,hA⟩
      exact ⟨⟨hj,hS,fun p hp=> hA p (mem_union_left _ hp)⟩,fun p hp=> hA p (mem_union_right _ hp)⟩
  unfold node base
  rw [heq]

theorem no_stop_sum_zero (Y : ℕ) (low : Finset ℕ) (a : ℕ→ℤ) (r b : StateRef)
    (rows : Rows) (n : ℕ) (s Q : Finset ℕ) (e : Bool) :
    (eval Y low a r b (fun _ _=> false) rows n s Q e).1=0 := by
  induction n generalizing s Q e with
  | zero => cases e <;> rfl
  | succ n ih => cases e <;> simp [eval,ih]

theorem eval_loss_nonneg (Y : ℕ) (low : Finset ℕ) (a : ℕ→ℤ) (r b : StateRef)
    (rows : Rows) (stop : Stop) (n : ℕ) (s Q : Finset ℕ) (e : Bool) :
    0≤(eval Y low a r b stop rows n s Q e).2 := by
  induction n generalizing s Q e with
  | zero =>
    cases e
    · exact le_max_left _ _
    · cases h : stop s Q <;> simp [eval,h]
  | succ n ih =>
    cases e
    · exact add_nonneg (le_max_left _ _) (sum_nonneg fun _ _=> ih _ _ _)
    · cases h : stop s Q
      · simpa only [eval,h,Bool.false_eq_true,ite_false] using
          add_nonneg (le_max_left 0 (b s Q true-base Y s low a)) (sum_nonneg fun p (_ : p∈ Q)=> ih (insert p s) (Q.filter (·< p)) false)
      · simp [eval,h]

/-- Exact inner normalization at an arbitrary already-selected outer set.
The supplied R' is the actual log_w(J_d), and no stopping is permitted.
The only missing bound on the right is the inner tree's own total raw
loss, not a postulated asymptotic count on an alternate interval. -/
theorem point_defect_le_inner_loss (Y u₀ u₁ : ℕ) (s₀ : Finset ℕ) (A : ℕ→ℤ)
    (M E v κ R' Γ : ℝ) (l : ℕ→ℝ) (e₀ : Bool)
    (hu : u₀≤ u₁) (hM : 0< M) (hE : 0< E) (hv : 0< v) (hκ : 0≤ κ)
    (hsel : ∀ p∈ s₀,p.Prime) (hdis : Disjoint s₀ (outer u₀ u₁))
    (hdom : if e₀ then beta E v u₁.primesLE< R' else 0< R')
    (cells : Cells E v Γ l u₀.primesLE (outer u₀ u₁)) :
    let low := u₀.primesLE
    let all := outer u₀ u₁
    let R₀ := R'+∑ p∈ s₀,(l p-Γ)
    let R := param R₀ Γ l
    let r := ref M E v κ low R
    let b := baseRef M E v κ low R
    let score := eval Y low A r b (fun _ _=> false) (keep R₀ Γ l) all.card s₀ all e₀
    localDefect Y M E v κ s₀ u₁.primesLE all A (fun _ _ _=> R') e₀≤ score.2/mass M s₀ := by
  let low := u₀.primesLE
  let all := outer u₀ u₁
  let R₀ := R'+∑ p∈ s₀,(l p-Γ)
  let R := param R₀ Γ l
  let r := ref M E v κ low R
  let b := baseRef M E v κ low R
  let rows := keep R₀ Γ l
  let stop : Stop := fun _ _=> false
  let score := eval Y low A r b stop rows all.card s₀ all e₀
  have hcover : low∪all=u₁.primesLE := cover hu
  have hR (e : Bool) : R s₀ all e=R' := by
    simp only [R,param,R₀]
    ring
  have hr (e : Bool) : r s₀ all e=baseRef M E v κ u₁.primesLE (fun _ _ _=> R') s₀ all e := by
    unfold r ref baseRef
    rw [hR,hcover]
  have hm : 0< mass M s₀ := mass_pos hM hsel
  have hp : ∀ p∈ low∪all,p.Prime := by
    rw [hcover]
    exact fun p hp=>(Nat.mem_primesLE.mp hp).2
  have hI : GeneralInvariant E v R₀ Γ l low all s₀ all e₀ := by
    refine ⟨Or.inl rfl,Subset.rfl,hdis,?_⟩
    cases e₀
    · change 0< R s₀ all false
      rw [hR]
      simpa only [Bool.false_eq_true,ite_false] using hdom
    · change beta E v (low∪all)< R s₀ all true
      rw [hcover,hR]
      simpa only [ite_true] using hdom
  have htree := scheduled_from Y low all A M E v κ R₀ Γ l stop hM hE hv hκ (separate _ _) hp
    s₀ all e₀ hI cells
  change score.1-score.2≤_ at htree
  rw [show score.1=0 from no_stop_sum_zero Y low A r b rows all.card s₀ all e₀,
    zero_sub,node_inner_is_base Y s₀ low all A,hcover] at htree
  change -score.2≤(if e₀ then base Y s₀ u₁.primesLE A-r s₀ all true else r s₀ all false-base Y s₀ u₁.primesLE A) at htree
  rw [hr true,hr false] at htree
  have hls : 0≤ score.2 := eval_loss_nonneg Y low A r b rows stop all.card s₀ all e₀
  have hraw : rawLoss Y M E v κ s₀ u₁.primesLE all A (fun _ _ _=> R') e₀≤ score.2 := by
    cases e₀ <;> simp only [rawLoss,Bool.false_eq_true,ite_false,ite_true] at htree ⊢ <;>
      apply max_le hls <;> linarith only [htree]
  rw [actual_raw_loss Y E v κ u₁.primesLE all A (fun _ _ _=> R') e₀ hM hsel] at hraw
  exact (le_div_iff₀ hm).mpr (by simpa only [mul_comm] using hraw)

end
end DotJac20261227.DayInnerPoint1912
