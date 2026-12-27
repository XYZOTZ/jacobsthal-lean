import DotJac20261227.Eq232IndependentDensity

open Finset
open scoped BigOperators
namespace DotJac20261227.Eq232RatesGeometry
noncomputable section
open DotJac20261227.Eq1944Integrated DotJac20261227.Eq232IndependentDensity
open JacobsthalQueue.ColumnExpectation
set_option maxHeartbeats 5000000

variable {P : Type*} [LinearOrder P]

omit [LinearOrder P] in
/-- (1918), with c(x) left explicit so the clean retention geometry does
not need to repeat the analytic proof of its lower bound. -/
theorem rates_ratio (v b0 : ℝ) (hv : 0≤v) (q : P→ℕ) (hq : ∀p,0<q p)
    (Δ c : P→ℝ) (h : ∀p,(q p:ℝ)=Δ p*Real.exp (v*c p)) (hc : ∀p,b0≤c p) :
    ∀p,Δ p/(q p:ℝ)≤Real.exp (-b0*v) := by
  intro p
  have hq' : 0<(q p:ℝ) := by exact_mod_cast hq p
  have hΔ : 0<Δ p := by
    have hp := Real.exp_pos (v*c p)
    have he := h p
    by_contra hn
    have hl := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hp.le
    linarith
  have he : Δ p/(q p:ℝ)=Real.exp (-(v*c p)) := by
    rw [h p,Real.exp_neg]
    field_simp
  rw [he]
  exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left (hc p) hv])

/-- Derive actual (1940) from (1921) and c≤1. The empty-overlap case
is included by the empty-column retention bound (from 1917). -/
theorem low_overlap_geometry {m : ℕ} (v : ℝ) (hv : 0<v) (_hlog : 0<Real.log v)
    (J : ℕ) (F : Finset (Fin m→P)) (q : P→ℕ) (hq : ∀p,0<q p)
    (Δ c : P→ℝ) (hΔ : ∀p,1≤Δ p) (hc : ∀p,c p≤1)
    (hRate : ∀p,(q p:ℝ)=Δ p*Real.exp (v*c p))
    (hret : ∀f∈F,(∏p∈col f,Δ p)≤(J:ℝ)*Real.exp (-(v*(v/Real.sqrt (Real.log v))/2))) :
    ∀f∈F,∀g∈F,((col f∩col g).card:ℝ)≤(v/Real.sqrt (Real.log v))/4 →
      Real.exp (v*(v/Real.sqrt (Real.log v))/4)≤(J:ℝ)/(∏p∈col f∩col g,(q p:ℝ)) := by
  classical
  intro f hf g _ hfg
  let B := col f∩col g
  let a := v/Real.sqrt (Real.log v)
  have hB : B⊆col f := inter_subset_left
  have hd : (∏p∈B,Δ p)≤∏p∈col f,Δ p := by
    rw [←prod_sdiff (f:=Δ) hB]
    apply le_mul_of_one_le_left (prod_nonneg (fun p _=>by linarith [hΔ p]))
    calc
      (1:ℝ) = ∏_p∈col f\B,(1:ℝ) := by simp
      _ ≤ _ := prod_le_prod₀ (fun p _=>by norm_num) (fun p _=>hΔ p)
  have he : ∏p∈B,Real.exp (v*c p)≤Real.exp (v*a/4) := by
    calc
      _ ≤ ∏_p∈B,Real.exp v := prod_le_prod₀ (fun p _=>(Real.exp_pos _).le)
        (fun p _=>Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (hc p) hv.le]))
      _ = Real.exp ((B.card:ℝ)*v) := by rw [prod_const,Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hfg hv.le])
  have hq' : 0<∏p∈B,(q p:ℝ) := prod_pos (fun p _=>by exact_mod_cast hq p)
  apply (le_div_iff₀ hq').mpr
  calc
    _ = Real.exp (v*a/4)*((∏p∈B,Δ p)*(∏p∈B,Real.exp (v*c p))) := by
      rw [←prod_mul_distrib]
      congr 1
      apply prod_congr rfl
      intro p _
      exact hRate p
    _ ≤ Real.exp (v*a/4)*(((J:ℝ)*Real.exp (-(v*a/2)))*Real.exp (v*a/4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hd.trans (hret f hf)) he (prod_nonneg (fun _ _=>(Real.exp_pos _).le)) (by positivity)) (Real.exp_pos _).le
    _ = _ := by
      rw [show Real.exp (-(v*a/2))=Real.exp (-v*a/4)*Real.exp (-v*a/4) by rw [←Real.exp_add];congr 1;ring]
      have hx : Real.exp (v*a/4)*Real.exp (-v*a/4)=1 := by rw [←Real.exp_add,show v*a/4+(-v*a/4)=0 by ring,Real.exp_zero]
      calc
        _ = (J:ℝ)*(Real.exp (v*a/4)*Real.exp (-v*a/4))*(Real.exp (v*a/4)*Real.exp (-v*a/4)) := by ring
        _ = _ := by rw [hx];ring

end
end DotJac20261227.Eq232RatesGeometry
#print axioms DotJac20261227.Eq232RatesGeometry.rates_ratio
#print axioms DotJac20261227.Eq232RatesGeometry.low_overlap_geometry