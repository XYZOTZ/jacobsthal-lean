import DotJac20261227.DayOuterModel170
import DotJac20261227.DayOuter1893
import DotJac20261227.DayInnerDefect1912

open Real Finset JacobsthalQueue.Cell
open scoped BigOperators
namespace DotJac20261227.DayTestingRecurrenceCore231
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open BuchstabBridge LinearSieveFunctions NormalizedDeficits
open DotJac20261227.DayOuterModel170 DotJac20261227.DayOuter1893
open DotJac20261227.DayActualMesh170 DotJac20261227.DayInnerDefect1912
noncomputable section

def signed (e:Bool) (x:ℝ) := if e then x else -x

def discrepancy (J:ℕ) (low:Finset ℕ) (a:ℕ→ℤ) (M E v κ:ℝ) (R:StateRef)
    (s Q:Finset ℕ) (e:Bool) := signed e (node J s low Q a-ref M E v κ low R s Q e)

theorem base_reference_even {M E v:ℝ} {s low Q:Finset ℕ} (R:StateRef)
    (hm:0 ≤ mass M s) (hb:0 < beta E v low)
    (hdom:1 < R s Q true/beta E v low) :
    baseRef M E v (beta E v low) low R s Q true ≤ mass M s := by
  unfold baseRef C kindF
  simp only [ite_true]
  rw [show beta E v low*(extendedEven (R s Q true/beta E v low)/beta E v low)=
    extendedEven (R s Q true/beta E v low) by field_simp [hb.ne']]
  exact (mul_le_mul_of_nonneg_left (extendedEven_le_one hdom) hm).trans_eq (by ring)

theorem base_reference_odd {M E v:ℝ} {s low Q:Finset ℕ} (R:StateRef)
    (hm:0 ≤ mass M s) (hb:0 < beta E v low)
    (hdom:1 ≤ R s Q false/beta E v low) :
    mass M s ≤ baseRef M E v (beta E v low) low R s Q false := by
  unfold baseRef C kindF
  simp only [Bool.false_eq_true,ite_false]
  rw [show beta E v low*(F sieveA (R s Q false/beta E v low)/beta E v low)=
    F sieveA (R s Q false/beta E v low) by field_simp [hb.ne']]
  have hh:= (deficits_pos hdom).2
  unfold upperDeficit at hh
  exact (show mass M s*1 ≤ mass M s*F sieveA (R s Q false/beta E v low) from
    mul_le_mul_of_nonneg_left (by linarith) hm).trans_eq' (by ring)

/-- True Buchstab recursion combined with the exact finite reference
inequality gives the *unclipped* signed base error used in (1936).
It is not the weaker nonnegative-defect bound of the outer tree. -/
theorem even_unclipped (J:ℕ) (low Q s:Finset ℕ) (a:ℕ→ℤ) (M E v κ:ℝ) (R:StateRef)
    (href:ref M E v κ low R s Q true ≤ baseRef M E v κ low R s Q true-
      ∑ p∈Q,ref M E v κ low R (insert p s) (prBelow Q p) false)
    (hbase:baseRef M E v κ low R s Q true ≤ mass M s) :
    base J s low a-mass M s+
      ∑p∈Q,discrepancy J low a M E v κ R (insert p s) (prBelow Q p) false ≤ 
      discrepancy J low a M E v κ R s Q true := by
  unfold discrepancy signed
  simp only [Bool.false_eq_true,ite_false,ite_true,neg_sub,sum_sub_distrib]
  have hr:=real_recursion J s low Q a
  change node J s low Q a+∑p∈Q,node J (insert p s) low (prBelow Q p) a=base J s low a at hr
  linarith only [href,hbase,hr]

theorem odd_unclipped (J:ℕ) (low Q T s:Finset ℕ) (a:ℕ→ℤ) (M E v κ:ℝ) (R:StateRef)
    (hT:T ⊆ Q)
    (href:baseRef M E v κ low R s Q false-
      ∑p∈T,ref M E v κ low R (insert p s) (prBelow Q p) true ≤ ref M E v κ low R s Q false)
    (hbase:mass M s ≤ baseRef M E v κ low R s Q false) :
    mass M s-base J s low a+
      ∑p∈T,discrepancy J low a M E v κ R (insert p s) (prBelow Q p) true ≤ 
      discrepancy J low a M E v κ R s Q false := by
  have hs:(∑p∈T,child J s low Q a p) ≤ ∑p∈Q,child J s low Q a p:=
    sum_le_sum_of_subset_of_nonneg hT (fun p _ _=>by unfold child node;positivity)
  unfold discrepancy signed
  simp only [ite_true,Bool.false_eq_true,ite_false,neg_sub,sum_sub_distrib]
  change _ ≤ ref M E v κ low R s Q false-node J s low Q a
  have hr:=real_recursion J s low Q a
  change node J s low Q a+∑p∈Q,node J (insert p s) low (prBelow Q p) a=base J s low a at hr
  change (∑p∈T,node J (insert p s) low (prBelow Q p) a) ≤ ∑p∈Q,node J (insert p s) low (prBelow Q p) a at hs
  linarith only [href,hbase,hs,hr]

/-- Exact terminal counts are bounded by their actual base and reference.
The loss is left in the W and s' scale, not charged against an arbitrary
symbolic count. -/
theorem terminal_unclipped (J:ℕ) (low Q s:Finset ℕ) (a:ℕ→ℤ) (M E v κ:ℝ) (R:StateRef)
    (e:Bool) (K:ℝ) (href0:0 ≤ ref M E v κ low R s Q e)
    (hrefK:ref M E v κ low R s Q e ≤ K*mass M s) :
    -(base J s low a+K*mass M s) ≤ discrepancy J low a M E v κ R s Q e := by
  have hB:0 ≤ base J s low a:=by unfold base;positivity
  have hS:0 ≤ node J s low Q a:=by unfold node;positivity
  have hSle:node J s low Q a ≤ base J s low a:=by
    have hh:=real_recursion J s low Q a
    have hsum:0 ≤ ∑p∈Q,child J s low Q a p:=sum_nonneg fun p _=>by unfold child node;positivity
    linarith
  unfold discrepancy signed
  cases e  <;> simp  <;> linarith only [hB,hS,hSle,href0,hrefK]

#print axioms base_reference_even
#print axioms base_reference_odd
#print axioms even_unclipped
#print axioms odd_unclipped
#print axioms terminal_unclipped
end
end DotJac20261227.DayTestingRecurrenceCore231
