import OAI.NumberTheory.Jacobsthal.Estimates.ReturnCompletionAlgebra

/-! An exact finite-time renewal equation on the genuine paired path kernel.
The term for a last unfinished excursion is retained as a measure, not inferred
from the iid law of the completed cycles. -/
namespace DotJac20261227.Eq1905Renewal
open Filter Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal
open OAI.Erdos970
open NumberTheoryLean.CostReturnLaw NumberTheoryLean.PairedCostProcess
noncomputable section

lemma comp_finite_sum (K : Kernel OddCost OddCost) (f : ℕ → Kernel OddCost OddCost) (n : ℕ) :
    K ∘ₖ (∑ j ∈ Finset.range n,f j) = ∑ j ∈ Finset.range n,(K ∘ₖ f j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,Finset.sum_range_succ,Kernel.comp_add_right,ih]

theorem paired_power_renewal (n : ℕ) :
    pairedCostKernel ^ n =
      costKilled ^ n +
        ∑ j ∈ Finset.range n,(pairedCostKernel ^ (n-(j+1))) ∘ₖ firstReturn j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' pairedCostKernel n]
    change pairedCostKernel ∘ₖ (pairedCostKernel^n) = _
    rw [ih,Kernel.comp_add_right,comp_finite_sum,Finset.sum_range_succ
      (f:=fun j => (pairedCostKernel^(n+1-(j+1))) ∘ₖ firstReturn j)]
    have h0 : pairedCostKernel ∘ₖ (costKilled ^ n) = firstReturn n + costKilled^(n+1) := by
      rw [←costCaptured_add_costKilled,Kernel.comp_add_left,pow_succ' costKilled n]
      rfl
    rw [h0]
    have h1 :
        (∑ j ∈ Finset.range n,pairedCostKernel ∘ₖ ((pairedCostKernel^(n-(j+1))) ∘ₖ firstReturn j)) =
        ∑ j ∈ Finset.range n,(pairedCostKernel^(n+1-(j+1))) ∘ₖ firstReturn j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjn := Finset.mem_range.mp hj
      rw [←Kernel.comp_assoc,show n+1-(j+1)=(n-(j+1))+1 by omega,pow_succ']
      rfl
    rw [h1,Nat.sub_self,pow_zero]
    have hid : (1 : Kernel OddCost OddCost) ∘ₖ firstReturn n = firstReturn n := Kernel.id_comp _
    rw [hid]
    ac_rfl

end
end DotJac20261227.Eq1905Renewal
