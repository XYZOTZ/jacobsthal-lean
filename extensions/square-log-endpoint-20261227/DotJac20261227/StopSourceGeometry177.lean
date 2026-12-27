import DotJac20261227.StopCommonInterval177

namespace DotJac20261227.StopSourceGeometry177
open StopCommonInterval177
noncomputable section

/-- Exact quantified error budget in the manuscript's common interval.
The two endpoint losses are bounded by 2B times the relative segment width.
This derivation works for either sign of A. -/
theorem common_loss {Q Y A q x h : ℝ} (hQ : 0 < Q) (hY : 2000 ≤ Y)
    (hq : 0 < q) (hx : 0 < x) (hh : 0 ≤ h)
    (hwidth : ((Q*Y+|A|)/(x*q))*(h/(x+h)) ≤ (Q*(Y/(x*q)))/4000) :
    Q/(x*q)+(|lowerAt Q A q x|+|upperAt Q Y A q x|)*(h/(x+h)) ≤
      (1/1000:ℝ)*Q*(Y/(x*q)) := by
  have hD := mul_pos hx hq
  have hY1 : 1 ≤ Y := by linarith
  have hQY : Q ≤ Q*Y := by nlinarith [mul_nonneg hQ.le (show 0 ≤ Y-1 by linarith)]
  have hQY0 : 0 ≤ Q*Y := mul_nonneg hQ.le (by linarith)
  have hlow : |lowerAt Q A q x| ≤ (Q*Y+|A|)/(x*q) := by
    unfold lowerAt
    rw [abs_div, abs_of_pos hD]
    apply div_le_div_of_nonneg_right _ hD.le
    have h : |Q-A| ≤ Q+|A| := by simpa [abs_of_pos hQ] using abs_sub_le Q 0 A
    exact h.trans (by linarith)
  have hupp : |upperAt Q Y A q x| ≤ (Q*Y+|A|)/(x*q) := by
    unfold upperAt
    rw [abs_div, abs_of_pos hD]
    exact div_le_div_of_nonneg_right (by simpa [abs_of_nonneg hQY0] using abs_sub_le (Q*Y) 0 A) hD.le
  have hfrac : 0 ≤ h/(x+h) := div_nonneg hh (by linarith)
  have hboth := mul_le_mul_of_nonneg_right (add_le_add hlow hupp) hfrac
  have hcorr : Q/(x*q) ≤ (Q*(Y/(x*q)))/2000 := by
    have hmul := mul_le_mul_of_nonneg_left hY hQ.le
    apply (le_div_iff₀ (by norm_num : 0 < (2000:ℝ))).mpr
    calc
      Q/(x*q)*2000 = (2000*Q)/(x*q) := by ring
      _ ≤ (Q*Y)/(x*q) := div_le_div_of_nonneg_right (by linarith only [hmul]) hD.le
      _ = _ := by ring
  nlinarith only [hboth,hcorr,hwidth]

/-- Choose the trimming threshold explicitly, not as a hidden analytic
premise: e=QJ/8000. Once the source subpower bound B≤QJ P^.005
holds and P^.005≥8000, both near-full prime geometry conditions follow.
This is enough for the verified .99 d cutoff and relative sieve. -/
theorem actual_trim {P Q J B : ℝ} (hP : 1 ≤ P) (hQ : 1 ≤ Q)
    (hJ : P^2 ≤ J) (hB : 0 < B)
    (hBbound : B ≤ Q*J*P^((1:ℝ)/200)) (hlarge : 8000 < P^((1:ℝ)/200)) :
    let e := Q*J/8000
    0 < e ∧ 6*e ≤ (1/1000:ℝ)*Q*J ∧
    P^(199/100:ℝ) < e ∧ P^(-(1/100):ℝ) ≤ e/B := by
  dsimp
  have hP0 : 0 < P := by linarith
  have hJ0 : 0 < J := lt_of_lt_of_le (sq_pos_of_pos hP0) hJ
  have hQ0 : 0 < Q := by linarith
  have hQJ := mul_pos hQ0 hJ0
  have hp200 := Real.rpow_pos_of_pos hP0 ((1:ℝ)/200)
  have hp100 : P^((1:ℝ)/100)=P^((1:ℝ)/200)*P^((1:ℝ)/200) := by
    rw [←Real.rpow_add hP0]; norm_num
  have heq : P^(199/100:ℝ)*P^((1:ℝ)/100)=P^2 := by
    rw [←Real.rpow_add hP0]
    norm_num [Real.rpow_natCast]
  have hpow : 8000 < P^((1:ℝ)/100) := by
    rw [hp100]
    nlinarith only [hlarge,sq_nonneg (P^((1:ℝ)/200)-8000)]
  have hcut : P^(199/100:ℝ)*8000 < Q*J := by
    calc
      _ < P^(199/100:ℝ)*P^((1:ℝ)/100) := mul_lt_mul_of_pos_left hpow (Real.rpow_pos_of_pos hP0 _)
      _ = P^2 := heq
      _ ≤ J := hJ
      _ ≤ Q*J := by nlinarith only [mul_nonneg (show 0 ≤ Q-1 by linarith) hJ0.le]
  have hsmall : P^(-(1/100):ℝ) ≤ (Q*J/8000)/B := by
    rw [Real.rpow_neg hP0.le, ←one_div]
    apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hP0 _) hB).mpr
    rw [one_mul,hp100]
    calc
      B ≤ Q*J*P^((1:ℝ)/200) := hBbound
      _ ≤ (Q*J/8000)*(P^((1:ℝ)/200)*P^((1:ℝ)/200)) := by
        nlinarith only [mul_nonneg (mul_nonneg hQJ.le hp200.le) (show 0 ≤ P^((1:ℝ)/200)-8000 by linarith)]
  refine ⟨by positivity,by linarith, (lt_div_iff₀ (by norm_num : 0 < (8000:ℝ))).mpr hcut,hsmall⟩

#print axioms common_loss
#print axioms actual_trim
end
end DotJac20261227.StopSourceGeometry177
