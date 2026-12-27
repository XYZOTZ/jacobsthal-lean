import Mathlib

/-! The two exact binomial budgets in source (1942) and (1944):
first with the old-prime penalty; second with the extra-prime scale tilt.
No unproved numerical combinatorics. -/
open Finset
open scoped BigOperators
namespace DotJac20261227.Eq175ChooseBudget
noncomputable section

theorem choose_le_two (n j : ℕ) : (Nat.choose n j:ℝ)≤(2:ℝ)^n := by
  have hp : (range n).powersetCard j⊆(range n).powerset :=
    fun D hD=>mem_powerset.mpr (mem_powersetCard.mp hD).1
  exact_mod_cast (show Nat.choose n j≤2^n by simpa [card_powersetCard] using card_le_card hp)

theorem truncated_choose_poly (n m : ℕ) (a : ℝ) (ha : 0≤a) :
    ∑j∈range (m+1),(Nat.choose n j:ℝ)*a^j≤(1+a)^n := by
  have hfull : ∑j∈range (n+1),(Nat.choose n j:ℝ)*a^j=(1+a)^n := by
    rw [add_comm (1:ℝ) a,add_pow]
    apply sum_congr rfl
    intro j _
    simp [mul_comm]
  have he : ∑j∈range (n+1),(Nat.choose n j:ℝ)*a^j =
      ∑j∈range (max n m+1),(Nat.choose n j:ℝ)*a^j := by
    apply sum_subset (range_subset_range.mpr (by omega))
    intro j hj hjn
    have hjn':n<j:=by rw [mem_range] at hjn;omega
    simp [Nat.choose_eq_zero_of_lt hjn']
  rw [← hfull,he]
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
    (fun j _ _=>mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha _))

theorem penalized_choose (n m : ℕ) (a : ℝ) (ha : 0≤a) :
    ∑j∈range (m+1),(Nat.choose n j:ℝ)*(Nat.choose m j:ℝ)*a^j ≤
      (2:ℝ)^m*(1+a)^n := by
  calc
    _ ≤ ∑j∈range (m+1),(2:ℝ)^m*((Nat.choose n j:ℝ)*a^j) := by
      apply sum_le_sum
      intro j _
      have := mul_le_mul_of_nonneg_right (choose_le_two m j)
        (mul_nonneg (Nat.cast_nonneg (n.choose j)) (pow_nonneg ha j))
      simpa only [mul_assoc,mul_left_comm,mul_comm] using this
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (truncated_choose_poly n m a ha) (by positivity)

theorem tilted_choose (n m : ℕ) (s : ℝ) (hs : 0<s) :
    ∑j∈range (m+1),(Nat.choose n j:ℝ)*(Nat.choose m j:ℝ) ≤ (1+s)^(n+m)/s^m := by
  have hfull : ∑j∈range (m+1),(Nat.choose m j:ℝ)*s^(m-j)=(1+s)^m := by
    rw [add_pow]
    apply sum_congr rfl
    intro j _
    simp [mul_comm]
  apply (le_div_iff₀ (pow_pos hs _)).mpr
  rw [sum_mul,pow_add]
  calc
    _ = ∑j∈range (m+1),((Nat.choose n j:ℝ)*s^j)*((Nat.choose m j:ℝ)*s^(m-j)) := by
      apply sum_congr rfl
      intro j hj
      have hle := mem_range.mp hj
      have he : s^m=s^j*s^(m-j) := by rw [←pow_add]; congr 1; omega
      rw [he]
      ring
    _ ≤ ∑j∈range (m+1),((Nat.choose n j:ℝ)*s^j)*(1+s)^m := by
      apply sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs.le _))
      rw [←hfull]
      exact single_le_sum (fun k _=>mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs.le _)) hj
    _ ≤ _ := by
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right (truncated_choose_poly n m s hs.le) (by positivity)

/-- Elementary exp bound exactly the scale in (1944), with n≤k*m. -/
theorem unweighted_choose (n m k : ℕ) (h : n≤k*m) :
    ∑j∈range (m+1),(Nat.choose n j:ℝ)*(Nat.choose m j:ℝ) ≤
      Real.exp (m:ℝ)*((k:ℝ)+1)^m := by
  let s : ℝ := 1/((k:ℝ)+1)
  have hs : 0<s := by dsimp [s];positivity
  have hpow : (1+s)^(n+m) ≤ Real.exp (m:ℝ) := by
    calc
      _ ≤ (Real.exp s)^(n+m) :=
        pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp s) _
      _ = Real.exp (((n+m:ℕ):ℝ)*s) := (Real.exp_nat_mul s _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have h' : (n+m:ℕ) ≤ (k+1)*m := by rw [Nat.add_mul,one_mul]; omega
        have h'' : (((n+m:ℕ):ℝ))≤((k:ℝ)+1)*(m:ℝ) := by exact_mod_cast h'
        dsimp [s]
        rw [mul_one_div]
        exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  apply (tilted_choose n m s hs).trans
  calc
    _ ≤ Real.exp (m:ℝ)/s^m := div_le_div_of_nonneg_right hpow (pow_pos hs _).le
    _ = _ := by
      dsimp [s]
      rw [div_pow,one_pow,div_div_eq_mul_div,div_one]

end
end DotJac20261227.Eq175ChooseBudget
#print axioms DotJac20261227.Eq175ChooseBudget.penalized_choose
#print axioms DotJac20261227.Eq175ChooseBudget.tilted_choose
#print axioms DotJac20261227.Eq175ChooseBudget.unweighted_choose