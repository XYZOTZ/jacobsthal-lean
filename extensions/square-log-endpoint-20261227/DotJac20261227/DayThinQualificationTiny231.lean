import DotJac20261227.DayThinQualification231

open Real Filter Finset
open scoped Topology BigOperators
namespace DotJac20261227.DayThinQualificationTiny231
open DotJac20261227.DayThinQualification231 DotJac20261227.DayThinActualRetention230
open DotJac20261227.DayBernoulli231
noncomputable section
open Classical

/-- The genuine qualification failure is negligible at the detection
scale: it is at most w^-61, hence o(w^-60). -/
theorem actual_qualification_tiny {δ:ℝ} (hδ:0 < δ) (hδ1:δ < 1) :
    ∀ᶠ w:ℝ in atTop,
      (∑S∈(choices w δ).powerset.filter
        (fun S=>∃ (i:Fin (height w)) (z:ℤ),3 < ∑a∈S,groupValue w i z a),
        weight (choices w δ) (selectionRate w) S)  ≤  w^(-61:ℝ) := by
  let a:ℝ:=(1-δ)/2
  have ha:0 < a:=by dsimp [a];linarith
  have hsmall:=(isLittleO_pow_exp_pos_mul_atTop 1 ha).bound (show (0:ℝ) < 1/100 by norm_num)
  filter_upwards [actual_qualification_failure hδ hδ1,
    tendsto_log_atTop.eventually hsmall,eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually_ge_atTop (20:ℝ)] with w hf hs hw hv
  let v:=log w
  have hw0:=zero_lt_one.trans hw
  have hv0:0 < v:=log_pos hw
  have hB:100*v ≤ w^a:=by
    simp only [pow_one,Real.norm_eq_abs,abs_of_pos (exp_pos _)] at hs
    change |v| ≤ 1/100*exp (a*v) at hs
    rw [abs_of_pos hv0] at hs
    rw [rpow_def_of_pos hw0]
    change 100*v ≤ exp (v*a)
    rw [mul_comm v a]
    linarith only [hs]
  have hlog:log (20*v^2) ≤ 3*v:=by
    rw [log_mul (by norm_num : (20:ℝ)≠0) (pow_ne_zero _ hv0.ne'),log_pow]
    have h20:log 20 ≤ 19:=by linarith [log_le_sub_one_of_pos (show 0 < (20:ℝ) by norm_num)]
    have hvlog:=log_le_sub_one_of_pos hv0
    norm_num
    linarith only [h20,hvlog,hv]
  have hpoly:20*v^2 ≤ exp (3*v):=by
    have :=exp_le_exp.mpr hlog
    rwa [exp_log (by positivity)] at this
  calc
    _ ≤ 20*v^2*exp (-(w^a)):=hf
    _ ≤ exp (3*v)*exp (-(w^a)):=mul_le_mul_of_nonneg_right hpoly (exp_pos _).le
    _=exp (3*v-w^a):=by rw [←exp_add];congr 1
    _ ≤ exp (-61*v):=exp_le_exp.mpr (by linarith only [hB,hv0])
    _=w^(-61:ℝ):=by rw [rpow_def_of_pos hw0];congr 1;ring

#print axioms actual_qualification_tiny
end
end DotJac20261227.DayThinQualificationTiny231
