import DotJac20261227.Eq1916LabelFlow

namespace DotJac20261227.Eq1916MeshBudget
open Finset Filter
open scoped BigOperators Topology
noncomputable section

/-- The exact constants in (1889),(1910) absorb all finite prefix errors
and the asymmetric odd-step epsilon. No dependence on the order or labels. -/
theorem budget {w h:ℝ} (hw:500≤w) (hv:1≤Real.log w) (hnn:0≤h)
    (hwidth:h≤w^(-20:ℝ)/Real.log w) {n:ℕ} (hn:n≤⌈100*Real.log w⌉₊) :
    (n:ℝ)*(w^(-10:ℝ)+h)+3*h+w^(-10:ℝ)/2≤w^(-8:ℝ) ∧
    w^(-8:ℝ)≤1/100 ∧ h≤1/100 := by
  have hw1 : 1<w:=by linarith
  have hw0:=zero_lt_one.trans hw1
  have hξ := Real.rpow_pos_of_pos hw0 (-20:ℝ)
  have hΓ := Real.rpow_pos_of_pos hw0 (-10:ℝ)
  have hceil := Nat.ceil_lt_add_one (show 0≤100*Real.log w by linarith)
  have hn' : (n:ℝ) ≤ (⌈100*Real.log w⌉₊:ℝ):=by exact_mod_cast hn
  have hN : (n:ℝ) ≤ 101*w := by linarith [Real.log_le_sub_one_of_pos hw0]
  have hsmall : h≤w^(-10:ℝ) :=
    (hwidth.trans (div_le_self hξ.le hv)).trans
      (Real.rpow_le_rpow_of_exponent_le hw1.le (by norm_num))
  have hid:w^(-10:ℝ)*w^2=w^(-8:ℝ):=by
    rw [←Real.rpow_two,←Real.rpow_add hw0]; norm_num
  have hM : (n:ℝ)*(w^(-10:ℝ)+h) ≤ 101*w*(2*w^(-10:ℝ)) :=
    mul_le_mul hN (by linarith) (by positivity) (by positivity)
  have hW : 202*w+4≤w^2 := by nlinarith [sq_nonneg (w-250)]
  have hlast:=mul_le_mul_of_nonneg_right hW hΓ.le
  have h₁ : w^(-8:ℝ)≤1/100 := by
    calc
      _ ≤ w^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le hw1.le (by norm_num)
      _ = w⁻¹ := Real.rpow_neg_one w
      _ ≤ _ := by simpa only [one_div] using (inv_anti₀ (by norm_num : (0:ℝ)<100) (by linarith : 100≤w))
  refine ⟨?_,h₁,hsmall.trans ((Real.rpow_le_rpow_of_exponent_le hw1.le (by norm_num : (-10:ℝ)≤ -8)).trans h₁)⟩
  rw [←hid]
  nlinarith only [hM,hlast,hsmall,hΓ.le]

end
end DotJac20261227.Eq1916MeshBudget