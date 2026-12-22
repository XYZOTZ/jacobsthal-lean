import PinnedReference
import FullCancellation
import ActualGain
open Real Set MeasureTheory Filter Topology
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open BuchstabBridge LinearSieveFunctions Erdos970Dependency.StandardBoundary NormalizedDeficits Dickman
namespace JacobsthalQueue.Fixed
open Flow
noncomputable section

/-- Absolute convergence and exact translated cancellation (1757) for
the genuine pinned reference sieve, not arbitrary test functions. -/
theorem pinned_four_cancel {Q : Pair} {D K b : ℝ} (hb : b∈Icc 1 D)
    (hK : 0≤K) (hf : PairCont Q)
    (fixed : ∀ i r x, x∈Icc 1 D → Q i r x=step Q i r x)
    (bounded : ∀ i r x, x∈Icc 1 D → |Q i r x|≤K) :
    fourAreas Q (fun x => f sieveA (x/b)/b) (fun x => F sieveA (x/b)/b) b =
      OddArea Q b+EvenArea Q b := by
  have hd (x : ℝ) (hx : 1≤x) : gap x ≤ sieveA*exp 3*exp (-x) := by
    calc
      _ ≤ sieveA*Dickman.rho (x-1) := by
        rw [gap_eq_rho hx]
        exact div_le_self (mul_nonneg sieveA_pos.le (rho_nonneg _)) hx
      _ ≤ sieveA*(exp 2*exp (-(x-1))) :=
        mul_le_mul_of_nonneg_left (rho_exp_bound (by linarith)) sieveA_pos.le
      _ = _ := by rw [mul_assoc,←exp_add,←exp_add]; ring_nf
  have hL (x : ℝ) (hx : 1≤x) : |f sieveA x-1| ≤ sieveA*exp 3*exp (-x) := by
    rw [abs_sub_comm,show 1-f sieveA x=lowerDeficit x by rfl,abs_of_pos (deficits_pos hx).1]
    apply le_trans _ (hd x hx)
    rw [←deficit_sum]; exact le_add_of_nonneg_right (deficits_pos hx).2.le
  have hU (x : ℝ) (hx : 1≤x) : |F sieveA x-1| ≤ sieveA*exp 3*exp (-x) := by
    rw [show F sieveA x-1=upperDeficit x by rfl,abs_of_pos (deficits_pos hx).2]
    apply le_trans _ (hd x hx)
    rw [←deficit_sum]; exact le_add_of_nonneg_left (deficits_pos hx).1.le

  apply cancel_four_of_decay hb hK hf fixed bounded _ _ (f_continuous _).continuousOn
    (fun x hx => (F_continuousAt _ (ne_of_gt (zero_lt_one.trans_le hx))).continuousWithinAt)
    (mul_pos sieveA_pos (exp_pos _)) hL hU

/-- What remains analytically for (1755) is a precise Leibniz step on the
genuine moving-boundary improper integral; the coefficient, the exact
cancellation and positivity are no longer hypotheses. -/
theorem pinned_gain_of_leibniz {Q : Pair} {D K b : ℝ} (hb : 2≤b) (hstrip : b≤D)
    (hK : 0≤K) (hf : PairCont Q)
    (fixed : ∀ i r x, x∈Icc 1 D → Q i r x=step Q i r x)
    (bounded : ∀ i r x, x∈Icc 1 D → |Q i r x|≤K)
    (hac12 : AbsolutelyContinuousOnInterval (Area Q (f sieveA) (F sieveA)) 1 2)
    (hac2b : AbsolutelyContinuousOnInterval (Area Q (f sieveA) (F sieveA)) 2 b)
    (leibniz : ∀ᵐ x ∂volume.restrict (Icc 1 b), deriv (Area Q (f sieveA) (F sieveA)) x =
        fourAreas Q (fun r => f sieveA (r/x)/x) (fun r => F sieveA (r/x)/x) x) :
    8/3+4*log (b/2)-(2+3*log 3)*(1/2-1/b) ≤ Area Q (f sieveA) (F sieveA) b ∧
    4*log (b/2)<Area Q (f sieveA) (F sieveA) b := by
  apply actual_gain_of_identification _ _ hb hstrip hK hf fixed bounded
    literal_standard_coefficient hac12 hac2b
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc,leibniz] with x hx h
  exact h.trans (pinned_four_cancel ⟨hx.1,hx.2.trans hstrip⟩ hK hf fixed bounded)

end
end JacobsthalQueue.Fixed