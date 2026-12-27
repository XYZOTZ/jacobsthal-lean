import DotJac20261227.SelbergUpperTwo177
import Mathlib

namespace DotJac20261227.MorningStopReference177
open Finset
noncomputable section

/- A finite rational harmonic certificate at n=128 removes the need for an
imported table of Euler's constant. Only exp(1) and log(2) from Mathlib enter. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem exp_gamma_lt_179 : Real.exp Real.eulerMascheroniConstant < 179/100 := by
  have hh : harmonic 128 < (54332/10000:ℚ) := by norm_num [harmonic, Finset.sum_range_succ]
  have hh' : (harmonic 128:ℝ) < (54332/10000:ℝ) := by
    have h := (Rat.cast_lt (K:=ℝ)).2 hh
    norm_num at h ⊢
  have hseq := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 128
  have hlog : Real.log 128=(7:ℝ)*Real.log 2 := by
    have e : (128:ℝ)=2^(7:ℕ) := by norm_num
    rw [e,Real.log_pow]; norm_num
  simp only [Real.eulerMascheroniSeq',OfNat.ofNat_ne_zero,ite_false,
    Nat.cast_ofNat,hlog] at hseq
  have hg : (43:ℝ)*Real.eulerMascheroniConstant ≤ 25 := by linarith only [hh',hseq,Real.log_two_gt_d9]
  have e1 : Real.exp 1≤272/100 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have h43 : (Real.exp Real.eulerMascheroniConstant)^43 ≤ (272/100:ℝ)^25 := by
    calc
      _ = Real.exp ((43:ℝ)*Real.eulerMascheroniConstant) := by rw [←Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (25:ℝ) := Real.exp_le_exp.mpr hg
      _ = (Real.exp 1)^25 := by rw [←Real.exp_nat_mul]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le e1 _
  by_contra hc
  have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤179/100) (le_of_not_gt hc) 43
  exact (by norm_num : ¬(179/100:ℝ)^43≤(272/100:ℝ)^25) (hu.trans h43)

/-- Original linear-sieve f(t) actually lies below .26 on [2,2.17].
Use the tangent to log at 1.17; this avoids an assumed monotonicity table. -/
theorem true_f_le_26 {t : ℝ} (ht : 2≤t) (hT : t≤217/100) :
    2*Real.exp Real.eulerMascheroniConstant*Real.log (t-1)/t ≤ 26/100 := by
  have hlog0 : 0≤Real.log (t-1) := Real.log_nonneg (by linarith)
  have hx : 0<t-1 := by linarith
  have hc : Real.log (117/100) ≤ 1575/10000 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).2
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤1575/10000) 4)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have ha := Real.log_le_sub_one_of_pos (div_pos hx (by norm_num : (0:ℝ)<117/100))
  rw [Real.log_div hx.ne' (by norm_num)] at ha
  apply (div_le_iff₀ (by linarith : 0<t)).2
  calc
    _ ≤ 2*(179/100)*Real.log (t-1) := mul_le_mul_of_nonneg_right (by linarith only [exp_gamma_lt_179]) hlog0
    _ ≤ _ := by linarith only [ha,hc,hT]

#print axioms exp_gamma_lt_179
#print axioms true_f_le_26
end
end DotJac20261227.MorningStopReference177


