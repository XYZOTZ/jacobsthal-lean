import DotJac20261227.DayPathSums170
import DotJac20261227.DayTrueLocalLoss170
import DotJac20261227.DayScheduledOuter170
import DotJac20261227.DayLogMiss170

open Finset Real
open scoped BigOperators
namespace DotJac20261227.DayLossPartition170
open DotJac20261227.DayOuterModel170 DotJac20261227.DayFirstStop170
open DotJac20261227.DayOuter1893 DotJac20261227.DayTrueLocalLoss170 DotJac20261227.DayPathFamilies170
open DotJac20261227.DayPathSums170 DotJac20261227.DayVisitedLoss170
open DotJac20261227.DayOuterTelescope DotJac20261227.DayScheduledOuter170
noncomputable section
open Classical

def defect (Y : ℕ) (M E v κ : ℝ) (low : Finset ℕ) (A : ℕ→ℤ) (R : StateRef) (a : State) :=
  localDefect Y M E v κ a.1 low a.2.1 A R a.2.2

theorem defect_nonneg (Y : ℕ) (M E v κ : ℝ) (low : Finset ℕ) (A : ℕ→ℤ) (R : StateRef) (a : State) :
    0≤ defect Y M E v κ low A R a := by
  unfold defect localDefect
  dsimp only
  split <;> exact le_max_left _ _

theorem weight_nonneg (s : Finset ℕ) : 0≤ weight s :=
  prod_nonneg fun p _=> by positivity

theorem weight_eq_inverse (s : Finset ℕ) : weight s=1/(∏ p∈ s,(p:ℝ)) := by
  simp [weight,one_div,Finset.prod_inv_distrib]

/-- The actual raw loss from the running first-stop tree becomes precisely a
sum of normalized defects weighted by the reciprocal product of its selected
primes. This is (1893)'s loss, not independently supplied numbers. -/
theorem true_loss_normalized (Y : ℕ) (M E v κ R₁ Γ : ℝ) (low all : Finset ℕ)
    (A : ℕ→ℤ) (l : ℕ→ℝ) (stop : Stop) (hM : 0< M) (hpr : ∀ p∈ all,p.Prime) :
    let R := param R₁ Γ l
    let r := ref M E v κ low R
    let b := baseRef M E v κ low R
    let rows := keep R₁ Γ l
    let H := visit stop rows false all.card ∅ all true
    (eval Y low A r b stop rows all.card ∅ all true).2/M =
      ∑ a∈ H,weight a.1*defect Y M E v κ low A R a := by
  let R := param R₁ Γ l
  let r := ref M E v κ low R
  let b := baseRef M E v κ low R
  let rows := keep R₁ Γ l
  have sub : ∀ s Q,rows s Q⊆ Q := fun _ _=> filter_subset .. 
  change (eval Y low A r b stop rows all.card ∅ all true).2/M =
    ∑ a∈visit stop rows false all.card ∅ all true,weight a.1*defect Y M E v κ low A R a
  rw [loss_sum_eq Y low A r b stop rows sub _ _ _ _ (disjoint_empty_left _)]
  unfold sumScore
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro a ha
  have hA : ∀ p∈ a.1,p.Prime := by
    intro p hp
    apply hpr p
    have hsub := (visit_bounds stop rows sub false all.card ∅ all true ha).2.1
    simpa using hsub hp
  change rawLoss Y M E v κ a.1 low a.2.1 A R a.2.2/M=_
  rw [normalized_actual_loss Y E v κ low a.2.1 A R a.2.2 hM hA,weight_eq_inverse]
  rfl

/-- Exact split by the genuine local error test (1896) and high-R cutoff.
Good nodes cost Θ(D⁻²v⁻¹²), bad nodes merely need the (1897) uniform
defect bound and small *uncovered* weight of the same visited family. -/
theorem normalized_partition_bound (H : Finset State) (R Df : State→ℝ)
    (K threshold err C Wbad highLoss : ℝ)
    (ht : 0≤ threshold)
    (lowWeight : (∑ a∈ H.filter (fun a=> R a≤ K),weight a.1)≤ C)
    (badWeight : (∑ a∈ H.filter (fun a=> R a≤ K ∧ threshold< Df a),weight a.1)≤ Wbad)
    (hmax : ∀ a∈ H,R a≤ K → Df a≤ err) (herr : 0≤ err)
    (highBound : (∑ a∈ H.filter (fun a=> K< R a),weight a.1*Df a)≤ highLoss) :
    (∑ a∈ H,weight a.1*Df a)≤ threshold*C+err*Wbad+highLoss := by
  let Hlo := H.filter (fun a=> R a≤ K)
  let Hhi := H.filter (fun a=> K< R a)
  let Hb := H.filter (fun a=> R a≤ K ∧ threshold< Df a)
  have hhigh : (∑ a∈ H,(if K< R a then weight a.1*Df a else 0))≤ highLoss := by
    rwa [←sum_filter]
  have hsmall : (∑ a∈ H,(if R a≤ K then threshold*weight a.1 else 0))≤ threshold*C := by
    rw [←sum_filter,←mul_sum]
    exact mul_le_mul_of_nonneg_left lowWeight ht
  have hbad : (∑ a∈ H,(if R a≤ K ∧ threshold< Df a then err*weight a.1 else 0))≤ err*Wbad := by
    rw [←sum_filter,←mul_sum]
    exact mul_le_mul_of_nonneg_left badWeight herr
  have hsum : (∑ a∈ H,weight a.1*Df a)≤∑ a∈ H,
      ((if K< R a then weight a.1*Df a else 0)+
      (if R a≤ K then threshold*weight a.1 else 0)+
      (if R a≤ K ∧ threshold< Df a then err*weight a.1 else 0)) := by
    apply sum_le_sum
    intro a ha
    by_cases hh : R a≤ K
    · have hhi := not_lt_of_ge hh
      by_cases hb : threshold< Df a
      · simp only [hhi,hh,hb,and_self,ite_false,ite_true,zero_add]
        nlinarith only [mul_le_mul_of_nonneg_left (hmax a ha hh) (weight_nonneg a.1),
          mul_nonneg ht (weight_nonneg a.1)]
      · simp only [hhi,hh,hb,and_false,ite_false,ite_true,zero_add,add_zero]
        simpa only [mul_comm threshold] using
          mul_le_mul_of_nonneg_left (le_of_not_gt hb) (weight_nonneg a.1)
    · have hhi := lt_of_not_ge hh
      simp [hh,hhi]
  simp only [sum_add_distrib] at hsum
  linarith only [hsum,hhigh,hsmall,hbad]

/-- This is the literal three-term normalized budget for a running actual
tree, with badWeight restricted to non-stopped reached states. This does not
establish any of the four arithmetic estimates that appear in its premises. -/
theorem actual_loss_budget (Y : ℕ) (M E v κ R₁ Γ : ℝ) (low all : Finset ℕ)
    (A : ℕ→ℤ) (l : ℕ→ℝ) (stop : Stop) (hM : 0< M) (hpr : ∀ p∈ all,p.Prime)
    {B D K C J q extra : ℝ} (hB : 0< B) (hv : 0< v) (hD : 0< D) (hJ : 0≤ J) :
    let R := param R₁ Γ l
    let r := ref M E v κ low R
    let b := baseRef M E v κ low R
    let rows := keep R₁ Γ l
    let H := visit stop rows false all.card ∅ all true
    let R' := fun a:State=> R a.1 a.2.1 a.2.2
    let df := defect Y M E v κ low A R
    let L := (eval Y low A r b stop rows all.card ∅ all true).2/M
    (∑ a∈ H.filter (fun a=> R' a≤ K),weight a.1) ≤ C*D^2*v^7/B^2 →
    (∑ a∈ H.filter (fun a=> R' a≤ K ∧ 2/(D^2*v^12)< df a),weight a.1) ≤ q*D^2/B^2 →
    (∀ a∈ H,R' a≤ K → df a≤ J*v^15/D^2) →
    (∑ a∈ H.filter (fun a=> K< R' a),weight a.1*df a) ≤ extra/B^2 →
    0≤ L ∧ L*B^2≤2*C/v^5+J*(q*v^15)+extra := by
  intro R r b rows H R' df L hL hbad hmax hhigh
  have hT : 0≤2/(D^2*v^12) := by positivity
  have hX : 0≤ J*v^15/D^2 := by positivity
  have hb := normalized_partition_bound H R' df K (2/(D^2*v^12))
    (J*v^15/D^2) (C*D^2*v^7/B^2) (q*D^2/B^2) (extra/B^2) hT hL hbad hmax hX hhigh
  have hsum : L=∑ a∈ H,weight a.1*df a := true_loss_normalized Y M E v κ R₁ Γ low all A l stop hM hpr
  refine ⟨?_,?_⟩
  · rw [hsum]
    exact sum_nonneg fun a _=> mul_nonneg (weight_nonneg a.1) (defect_nonneg ..)
  · rw [hsum]
    have hh := mul_le_mul_of_nonneg_right hb (sq_nonneg B)
    refine hh.trans_eq ?_
    field_simp [hB.ne',hD.ne',hv.ne']

end
end DotJac20261227.DayLossPartition170
