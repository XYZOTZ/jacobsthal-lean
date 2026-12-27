import Mathlib

/-! The finite covariance summation of (1939). Low overlap is charged as
the product of two relative mean errors; high overlap as a nonnegative
weighted conditional sum. This theorem makes each required numeric estimate
explicit. -/
open Finset
open scoped BigOperators
namespace DotJac20261227.Eq1939Variance
noncomputable section

def mean {Ω : Type*} (S : Finset Ω) (f : Ω→ℝ) : ℝ :=
  (∑ω∈S,f ω)/(S.card:ℝ)

theorem raw_variance {Ω C : Type*} [DecidableEq C]
    (S : Finset Ω) (G : Finset C) (Z : C→Ω→ℝ) (μ : C→ℝ)
    (large : C→C→Prop) [∀ i j,Decidable (large i j)]
    (hS : 0<S.card) (hμ : ∀ i∈G,0≤μ i)
    (hmeans : ∀i∈G,mean S (Z i)=μ i)
    (ε B : ℝ) (_he : 0≤ε)
    (hsmall : ∀i∈G,∀j∈G,¬large i j →
      |∑ω∈S,(Z i ω-μ i)*(Z j ω-μ j)|≤ (S.card:ℝ)*(ε^2*μ i*μ j))
    (hbig : ∀i∈G,∑ω∈S,Z i ω*(∑j∈G.filter (large i),Z j ω) ≤
      (S.card:ℝ)*μ i*B) :
    ∑ω∈S,((∑i∈G,Z i ω)-(∑i∈G,μ i))^2 ≤
      (S.card:ℝ)*(ε^2*(∑i∈G,μ i)^2+B*(∑i∈G,μ i)) := by
  classical
  let N:ℝ:=S.card
  have hNp : 0<N := by
    change 0<(S.card:ℝ)
    exact_mod_cast hS
  have hmean (i : C) (hi : i∈G) : ∑ω∈S,Z i ω = N*μ i := by
    have h:=hmeans i hi
    unfold mean at h
    exact ((div_eq_iff hNp.ne').mp h).trans (by ring)
  let F:=fun i j => ∑ω∈S,(Z i ω-μ i)*(Z j ω-μ j)
  have hcov (i j : C) (hi : i∈G) (hj : j∈G) :
      F i j = (∑ω∈S,Z i ω*Z j ω)-N*μ i*μ j := by
    unfold F
    simp_rw [sub_mul,mul_sub]
    repeat rw [sum_sub_distrib]
    rw [← sum_mul,← mul_sum,hmean i hi,hmean j hj,sum_const,nsmul_eq_mul]
    ring
  have hsmall' (i : C) (hi : i∈G) :
      ∑j∈G.filter (fun j=>¬large i j),F i j ≤
      N*ε^2*μ i*(∑j∈G,μ j) := by
    calc
      _ ≤ ∑j∈G.filter (fun j=>¬large i j),N*(ε^2*μ i*μ j) :=
       sum_le_sum (fun j hj=>(le_abs_self _).trans (hsmall i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2))
      _ = N*ε^2*μ i*(∑j∈G.filter (fun j=>¬large i j),μ j) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j hj _=>hμ j hj))
        (mul_nonneg (mul_nonneg hNp.le (sq_nonneg ε)) (hμ i hi))
  have hlarge' (i : C) (hi : i∈G) :
      ∑j∈G.filter (large i),F i j ≤ N*μ i*B := by
    calc
      _ ≤ ∑j∈G.filter (large i),∑ω∈S,Z i ω*Z j ω := by
        apply sum_le_sum
        intro j hj
        rw [hcov i j hi (mem_filter.mp hj).1]
        have hn : 0≤N*μ i*μ j := mul_nonneg (mul_nonneg hNp.le (hμ i hi)) (hμ j (mem_filter.mp hj).1)
        linarith
      _ = ∑ω∈S,Z i ω*(∑j∈G.filter (large i),Z j ω) := by
        rw [sum_comm]
        simp_rw [mul_sum]
      _ ≤ _ := hbig i hi
  have hrow (i : C) (hi : i∈G) :
      ∑j∈G,F i j ≤ N*ε^2*μ i*(∑j∈G,μ j) + N*μ i*B := by
    rw [← sum_filter_add_sum_filter_not G (large i) (F i)]
    linarith only [hsmall' i hi,hlarge' i hi]
  have hexpand : ∑ω∈S,((∑i∈G,Z i ω)-(∑i∈G,μ i))^2 =
      ∑i∈G,∑j∈G,F i j := by
    simp_rw [← sum_sub_distrib,pow_two,sum_mul,mul_sum]
    unfold F
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    exact sum_comm
  rw [hexpand]
  apply (sum_le_sum (fun i hi=>hrow i hi)).trans_eq
  rw [sum_add_distrib]
  calc
    _ = N*ε^2*(∑i∈G,μ i)^2+N*B*(∑i∈G,μ i) := by
      congr 1
      · calc
          _ = ∑i∈G,μ i*(N*ε^2*(∑j∈G,μ j)) := by
            apply sum_congr rfl
            intro i _
            ring
          _ = _ := by rw [←sum_mul];ring
      · rw [mul_sum]
        apply sum_congr rfl
        intro i _
        ring
    _ = _ := by ring

end
end DotJac20261227.Eq1939Variance
#print axioms DotJac20261227.Eq1939Variance.raw_variance