import OAI.NumberTheory.PrimeGaps.PrincipalGrowth
import OAI.NumberTheory.Jacobsthal.Analysis.LocalZeroLogDerivative
import OAI.NumberTheory.DirichletL.Nonvanishing

namespace DotJac20261227.PrincipalFixed
open Complex Filter Topology
open OAI.LargePrimeGaps
open OAI.Erdos970.Erdos970Dependency.SiegelWalfisz
open scoped BigOperators

noncomputable section

/-- The actual conductor-one regularized principal L-function. -/
def F : ℂ→ℂ := poleRemovedL (1 : DirichletCharacter ℂ 1)

theorem F_differentiable : Differentiable ℂ F := poleRemovedL_differentiable 1

theorem F_eq_mul_zeta {s : ℂ} (hs : s≠1) :
    F s = (s-1)*riemannZeta s := by
  simp only [F,poleRemovedL,ite_true,DirichletCharacter.LFunctionTrivChar₁,
    Function.update_of_ne hs,DirichletCharacter.LFunctionTrivChar,
    DirichletCharacter.LFunction_modOne_eq]

theorem F_nonzero {s : ℂ} (hs : (7/8:ℝ)<s.re) : F s ≠ 0 := by
  by_cases h : s=1
  · subst s
    have hh : F 1 = 1 := by
      simpa only [F,poleRemovedL,ite_true,sub_self,zero_mul,zero_add] using
        (poleRemovedZeta_eq (s:=1) (by norm_num))
    rw [hh]
    norm_num
  · rw [F_eq_mul_zeta h]
    exact mul_ne_zero (sub_ne_zero.mpr h) (OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re hs)

/-- Both centers are in [5/4,7/4]. Their common radius 37/100 is strictly
inside Re>7/8. It is also just large enough to cover [15/16,2] using the
17/20 inner-radius conclusion of the existing zero log derivative theorem. -/
def center (σ₀ t : ℝ) : ℂ := (σ₀:ℂ)+I*(t:ℂ)
def point (σ₀ t : ℝ) (w : ℂ) : ℂ := center σ₀ t+(37/100:ℂ)*w
def normalized (σ₀ t : ℝ) (w : ℂ) : ℂ := F (point σ₀ t w)/F (center σ₀ t)

theorem point_re (σ₀ t : ℝ) (w : ℂ) :
    (point σ₀ t w).re = σ₀+(37/100:ℝ)*w.re := by
  simp [point,center]

theorem point_safe {σ₀ t : ℝ} (hσ : (5/4:ℝ)≤σ₀) {w : ℂ} (hw : ‖w‖≤1) :
    (7/8:ℝ)<(point σ₀ t w).re := by
  have h := (abs_le.mp ((Complex.abs_re_le_norm w).trans hw)).1
  rw [point_re]
  linarith

theorem center_safe {σ₀ t : ℝ} (hσ : (5/4:ℝ)≤σ₀) :
    F (center σ₀ t)≠0 := by
  apply F_nonzero
  simp [center]
  linarith

theorem point_norm {σ₀ t : ℝ} (hσ : (5/4:ℝ)≤σ₀) (hσ' : σ₀≤7/4)
    {w : ℂ} (hw : ‖w‖≤1) : ‖point σ₀ t w‖+2≤|t|+6 := by
  have hc : ‖center σ₀ t‖≤σ₀+|t| := by
    simpa [center,norm_mul,Real.norm_eq_abs,abs_of_nonneg (show 0≤σ₀ by linarith)] using
      norm_add_le ((σ₀:ℂ)) (I*(t:ℂ))
  have h := norm_add_le (center σ₀ t) ((37/100:ℂ)*w)
  have hn : ‖(37/100:ℂ)*w‖=(37/100:ℝ)*‖w‖ := by rw [norm_mul]; norm_num
  rw [hn] at h
  change ‖point σ₀ t w‖≤_ at h
  linarith

theorem normalized_analytic (σ₀ t : ℝ) (w : ℂ) :
    AnalyticAt ℂ (normalized σ₀ t) w := by
  have hF := F_differentiable
  have hd : Differentiable ℂ (normalized σ₀ t) := by
    unfold normalized point
    fun_prop
  exact hd.analyticAt w

theorem normalized_zero {σ₀ t : ℝ} (hσ : (5/4:ℝ)≤σ₀) :
    normalized σ₀ t 0=1 := by
  unfold normalized point
  simp only [mul_zero,add_zero]
  exact div_self (center_safe hσ)

theorem normalized_nonzero {σ₀ t : ℝ} (hσ : (5/4:ℝ)≤σ₀) {w : ℂ} (hw : ‖w‖≤1) :
    normalized σ₀ t w≠0 :=
  div_ne_zero (F_nonzero (point_safe hσ hw)) (center_safe hσ)

theorem normalized_log_derivative {σ₀ t : ℝ} (hσ : (5/4:ℝ)≤σ₀) (w : ℂ)
    (hw : ‖w‖≤1) :
    deriv (normalized σ₀ t) w/normalized σ₀ t w =
      (37/100:ℂ)*(deriv F (point σ₀ t w)/F (point σ₀ t w)) := by
  have hn := center_safe (t:=t) hσ
  have hz := F_nonzero (point_safe (t:=t) hσ hw)
  have hp : HasDerivAt (point σ₀ t) (37/100:ℂ) w := by
    simpa only [point,id_eq,mul_one] using!
      (((hasDerivAt_id w).const_mul (37/100:ℂ)).const_add (center σ₀ t))
  have hd := ((F_differentiable.differentiableAt.hasDerivAt.comp w hp)).div_const
    (F (center σ₀ t))
  change HasDerivAt (normalized σ₀ t)
    ((deriv F (point σ₀ t w)*(37/100:ℂ))/F (center σ₀ t)) w at hd
  rw [hd.deriv]
  unfold normalized
  field_simp [hn,hz]

/-- Existing zeta regular series growth gives a uniform quadratic envelope,
while center lower bound uses the already verified ε=1 principal result. -/
theorem normalized_envelope :
    ∃ A : ℝ, 2≤A ∧ ∀ σ₀ t : ℝ, (5/4:ℝ)≤σ₀ → σ₀≤7/4 →
      ∀ w : ℂ, ‖w‖≤1 → ‖normalized σ₀ t w‖≤A*(|t|+6)^2 := by
  obtain ⟨K,hK,hreg⟩ := zetaRegular_bounds (ε:=1/2) (by norm_num) (by norm_num)
  obtain ⟨c,hc,hlower⟩ := principal_strip_lower (ε:=1) (by norm_num) (by norm_num)
  let A : ℝ := max 2 ((K+1)/c)
  refine ⟨A,le_max_left _ _,?_⟩
  intro σ₀ t hσ hσ' w hw
  let X : ℝ := |t|+6
  let z := point σ₀ t w
  have hX : 1≤X := by dsimp [X]; linarith [abs_nonneg t]
  have hzre : (7/8:ℝ)<z.re := point_safe hσ hw
  have hzN : ‖z‖+2≤X := point_norm hσ hσ' hw
  have hr : ‖zetaRegular z‖≤K*(‖z‖+2) := by
    have hh := (hreg z (by norm_num; linarith)).1
    simpa only [show (2:ℝ)*(1/2)=1 by norm_num,Real.rpow_one] using hh
  have hr' : ‖zetaRegular z‖≤K*X := hr.trans (mul_le_mul_of_nonneg_left hzN (by linarith))
  have hnorm : ‖z-1‖≤X := by
    have hh := norm_sub_le z 1
    simp only [norm_one] at hh
    linarith
  have hF : ‖F z‖≤(K+1)*X^2 := by
    have he : F z=(z-1)*zetaRegular z+1 := by
      simpa only [F,poleRemovedL,ite_true] using poleRemovedZeta_eq (s:=z) (by linarith)
    rw [he]
    calc
      _ ≤ ‖z-1‖*‖zetaRegular z‖+1 := by
        simpa only [norm_mul,norm_one] using norm_add_le ((z-1)*zetaRegular z) 1
      _ ≤ X*(K*X)+1 := by gcongr
      _ ≤ _ := by nlinarith
  have hlow : c≤‖F (center σ₀ t)‖ := by
    have hh := hlower σ₀ t (by linarith) (by linarith)
    rw [Real.rpow_one,mul_div_cancel_right₀ _ (by positivity)] at hh
    exact hh
  unfold normalized
  rw [norm_div]
  change ‖F z‖/‖F (center σ₀ t)‖≤A*X^2
  calc
    _ ≤ ((K+1)*X^2)/c := (div_le_div_of_nonneg_right hF (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) hc hlow)
    _ = ((K+1)/c)*X^2 := by ring
    _ ≤ A*X^2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Logarithmic derivative of the actual regularized zeta function, on each
safe disk. Since no zero is present, the local zero sum vanishes exactly. -/
theorem uniform_principal_disk_log_derivative :
    ∃ C : ℝ, 0<C ∧ ∀ σ₀ t : ℝ, (5/4:ℝ)≤σ₀ → σ₀≤7/4 →
      ∀ w : ℂ, ‖w‖≤17/20 →
        ‖deriv F (point σ₀ t w)/F (point σ₀ t w)‖≤C*Real.log (|t|+6) := by
  classical
  obtain ⟨A,hA,hEnv⟩ := normalized_envelope
  obtain ⟨C₀,hC₀,hLocal⟩ := exists_local_zero_log_derivative_constant
  have hAp : 0<A := by linarith
  have hlogA : 0≤Real.log A := Real.log_nonneg (by linarith)
  refine ⟨C₀*(Real.log A+2)/(37/100),by positivity,?_⟩
  intro σ₀ t hσ hσ' w hw
  let X : ℝ := |t|+6
  let B : ℝ := A*X^2
  have hX : 1≤X := by dsimp [X]; linarith [abs_nonneg t]
  have hXp : 0<X := by linarith
  have hB : 1<B := by
    have hAX : A≤A*X^2 := le_mul_of_one_le_right hAp.le (one_le_pow₀ hX)
    dsimp [B]
    linarith
  obtain ⟨S,hS,hApprox⟩ := hLocal B hB (normalized σ₀ t)
    (fun z _ ↦ normalized_analytic σ₀ t z) (normalized_zero hσ)
    (fun z hz ↦ hEnv σ₀ t hσ hσ' z (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz))
  have hEmpty : S=∅ := by
    ext rho
    simp only [Finset.notMem_empty, iff_false]
    intro hrho
    obtain ⟨hNorm,hZero⟩ := (hS rho).mp hrho
    exact normalized_nonzero hσ (hNorm.trans (by norm_num)) hZero
  have hw1 : ‖w‖≤1 := hw.trans (by norm_num)
  have hh := hApprox w hw (normalized_nonzero hσ hw1)
  rw [hEmpty,Finset.sum_empty,sub_zero,normalized_log_derivative hσ w hw1,norm_mul] at hh
  have hscale : ‖(37/100:ℂ)‖=(37/100:ℝ) := by norm_num
  rw [hscale] at hh
  have hlogX : 1≤Real.log X := by
    apply le_of_lt
    apply (Real.lt_log_iff_exp_lt hXp).mpr
    exact Real.exp_one_lt_three.trans (by dsimp [X]; linarith [abs_nonneg t])
  have hlogB : Real.log B≤(Real.log A+2)*Real.log X := by
    dsimp [B]
    rw [Real.log_mul hAp.ne' (pow_ne_zero _ hXp.ne'),Real.log_pow]
    have hmul := mul_le_mul_of_nonneg_left hlogX hlogA
    rw [mul_one] at hmul
    calc
      _ = Real.log A+(2:ℝ)*Real.log X := by norm_num
      _ ≤ Real.log A*Real.log X+2*Real.log X := add_le_add hmul le_rfl
      _ = _ := by ring
  have hfinal := hh.trans (mul_le_mul_of_nonneg_left hlogB hC₀.le)
  change ‖deriv F (point σ₀ t w)/F (point σ₀ t w)‖≤
    C₀*(Real.log A+2)/(37/100)*Real.log X
  have hscaled : (37/100:ℝ)*(C₀*(Real.log A+2)/(37/100)*Real.log X) =
      C₀*((Real.log A+2)*Real.log X) := by ring
  rw [←hscaled] at hfinal
  linarith

/-- Uniform actual principal fixed strip bound, with no zero-free envelope
or unproved analytic assumption inserted as a premise. -/
theorem fixedPlane_principal_logDerivative :
    ∃ C : ℝ,0<C ∧ ∀ σ t : ℝ, (15/16:ℝ)≤σ → σ≤2 →
      ‖deriv F ((σ:ℂ)+I*(t:ℂ))/F ((σ:ℂ)+I*(t:ℂ))‖≤C*Real.log (|t|+6) := by
  obtain ⟨C,hC,hDisk⟩ := uniform_principal_disk_log_derivative
  refine ⟨C,hC,?_⟩
  intro σ t hσ hσ'
  let σ₀ : ℝ := if σ≤3/2 then 5/4 else 7/4
  let w : ℂ := (((σ-σ₀)/(37/100):ℝ):ℂ)
  have hσ₀ : (5/4:ℝ)≤σ₀ := by dsimp [σ₀]; split <;> norm_num
  have hσ₀' : σ₀≤7/4 := by dsimp [σ₀]; split <;> norm_num
  have hw : ‖w‖≤17/20 := by
    change ‖(((σ-σ₀)/(37/100):ℝ):ℂ)‖≤17/20
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    dsimp [σ₀]
    split <;> constructor <;> linarith
  have he : point σ₀ t w=(σ:ℂ)+I*(t:ℂ) := by
    unfold point center w
    push_cast
    ring
  simpa only [he] using hDisk σ₀ t hσ₀ hσ₀' w hw

/-- The exact pole subtraction needed to pass from regularized bound
to the zeta logarithmic derivative away from s=1. -/
theorem zeta_log_derivative_eq {s : ℂ} (hs : (7/8:ℝ)<s.re) (h1 : s≠1) :
    deriv riemannZeta s/riemannZeta s = deriv F s/F s-1/(s-1) := by
  have hz := OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re hs
  have he : F =ᶠ[𝓝 s] (fun z ↦ (z-1)*riemannZeta z) := by
    filter_upwards [eventually_ne_nhds h1] with z hz1
    exact F_eq_mul_zeta hz1
  have hd := (((hasDerivAt_id s).sub_const 1).mul (differentiableAt_riemannZeta h1).hasDerivAt)
  change HasDerivAt (fun z : ℂ ↦ (z-1)*riemannZeta z)
    (1*riemannZeta s+(s-1)*deriv riemannZeta s) s at hd
  rw [he.deriv_eq,hd.deriv,F_eq_mul_zeta h1]
  simp only [one_mul]
  field_simp [hz,sub_ne_zero.mpr h1]
  ring

#print axioms F_nonzero
#print axioms normalized_envelope
#print axioms normalized_log_derivative
#print axioms uniform_principal_disk_log_derivative
#print axioms fixedPlane_principal_logDerivative
#print axioms zeta_log_derivative_eq

end
end DotJac20261227.PrincipalFixed




