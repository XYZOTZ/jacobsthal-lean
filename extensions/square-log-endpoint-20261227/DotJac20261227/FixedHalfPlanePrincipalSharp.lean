import DotJac20261227.FixedHalfPlanePrincipalRiesz
import DotJac20261227.FixedHalfPlaneSharp

open scoped BigOperators
open Complex MeasureTheory

namespace DotJac20261227.PrincipalFixed
open OAI.Erdos970.Erdos970Dependency.SiegelWalfisz

noncomputable def poleIntegrand (X : ℝ) (s : ℂ) : ℂ :=
  (1/(s-1))*rieszKernel s*(X:ℂ)^s

noncomputable def principalCoeff (n : ℕ) : ℂ :=
  (1:DirichletCharacter ℂ 1) n*(ArithmeticFunction.vonMangoldt n:ℂ)

lemma inverse_cpow_neg {X : ℝ} (hX : 0<X) (s : ℂ) :
    ((1/X:ℝ):ℂ)^(-s) = (X:ℂ)^s := by
  rw [one_div,Complex.ofReal_inv,Complex.inv_cpow_ofReal_nonneg hX.le,
    Complex.cpow_neg,inv_inv]

lemma poleIntegrand_eq {X : ℝ} (hX : 0<X) (t : ℝ) :
    poleIntegrand X ((2:ℂ)+(t:ℂ)*I) =
      (((1/X:ℝ):ℂ)^(-((2:ℂ)+(t:ℂ)*I))) *
      (1/((((2:ℂ)+(t:ℂ)*I)-1)*((2:ℂ)+(t:ℂ)*I)*(((2:ℂ)+(t:ℂ)*I)+1))) := by
  rw [inverse_cpow_neg hX]
  let s : ℂ := 2+(t:ℂ)*I
  have hs : s.re=2 := by simp [s]
  have hs0 : s≠0 := by intro h; have h' := congrArg Complex.re h; norm_num [hs] at h'
  have hs1 : s-1≠0 := by intro h; have h' := congrArg Complex.re h; norm_num [Complex.sub_re,hs] at h'
  have hs2 : s+1≠0 := by intro h; have h' := congrArg Complex.re h; norm_num [Complex.add_re,hs] at h'
  change poleIntegrand X s = (X:ℂ)^s*(1/((s-1)*s*(s+1)))
  unfold poleIntegrand rieszKernel
  field_simp

lemma poleIntegrand_integrable {X : ℝ} (hX : 0<X) :
    Integrable (fun t:ℝ => poleIntegrand X ((2:ℂ)+(t:ℂ)*I)) := by
  have ht := OAI.LargePrimeGaps.mellinInv_integrable
    (one_div_pos.mpr hX) (OAI.LargePrimeGaps.poleRiesz_verticalIntegrable
      (show (1:ℝ)<2 by norm_num))
  convert ht using 1
  funext t
  simpa using poleIntegrand_eq hX t

lemma poleIntegrand_main {X : ℝ} (hX : 1≤X) :
    mellinFactor * ∫ t:ℝ, poleIntegrand X ((2:ℂ)+(t:ℂ)*I) =
      ((X/2-1+1/(2*X):ℝ):ℂ) := by
  have hXp : 0<X := by linarith
  have hm := OAI.LargePrimeGaps.poleRiesz_mellinInv
    (show (1:ℝ)<2 by norm_num) (one_div_pos.mpr hXp)
  rw [OAI.LargePrimeGaps.poleRieszKernel_inv hX] at hm
  unfold mellinInv at hm
  simp only [smul_eq_mul,Complex.real_smul] at hm
  simp_rw [poleIntegrand_eq hXp]
  exact hm

lemma characterRiesz_principal_split (X t : ℝ) :
    characterRieszIntegrand (1:DirichletCharacter ℂ 1) X ((2:ℂ)+(t:ℂ)*I) =
      regularRiesz X ((2:ℂ)+(t:ℂ)*I) + poleIntegrand X ((2:ℂ)+(t:ℂ)*I) := by
  let s : ℂ := 2+(t:ℂ)*I
  have hs : s.re=2 := by simp [s]
  have hs1 : s≠1 := by intro h; have h' := congrArg Complex.re h; norm_num [hs] at h'
  have he := zeta_log_derivative_eq (s:=s) (by rw [hs]; norm_num) hs1
  change characterRieszIntegrand (1:DirichletCharacter ℂ 1) X s =
    regularRiesz X s + poleIntegrand X s
  unfold characterRieszIntegrand regularRiesz poleIntegrand
  rw [logDeriv_apply,DirichletCharacter.LFunction_modOne_eq,he]
  ring

lemma principal_riesz_identity {X : ℝ} (hX : 1≤X) :
    rieszSum principalCoeff X - ((X/2-1+1/(2*X):ℝ):ℂ) =
      mellinFactor * ∫ t:ℝ, regularRiesz X ((2:ℂ)+(t:ℂ)*I) := by
  have hXp : 0<X := by linarith
  obtain ⟨B,hB,hR⟩ := regularRiesz_right_tails
  have hreg := (hR X 1 hXp zero_lt_one).1
  have hpole := poleIntegrand_integrable hXp
  unfold principalCoeff
  rw [finite_riesz_eq_integrand (1:DirichletCharacter ℂ 1)
    (show (1:ℝ)<2 by norm_num) hXp]
  norm_num only [Complex.ofReal_ofNat]
  simp_rw [characterRiesz_principal_split]
  rw [integral_add hreg hpole,mul_add,poleIntegrand_main hX,add_sub_cancel_right]

theorem principal_riesz_fixed :
    ∃ K : ℝ, 0<K ∧ ∀ X : ℝ, 1≤X →
      ‖rieszSum principalCoeff X - ((X/2-1+1/(2*X):ℝ):ℂ)‖ ≤
      K*(modulusHeight 1 X)^3*X^(15/16:ℝ) := by
  obtain ⟨C,hC,B,hB,hcontour⟩ := regularRiesz_contour
  let P : ℝ := 4*Real.pi*C+16*C+8*B
  let K : ℝ := (1/(2*Real.pi))*P*8
  refine ⟨K,by dsimp [K,P]; positivity,?_⟩
  intro X hX
  have hXp : 0<X := by linarith
  let H := modulusHeight 1 (X^2)
  let G := modulusHeight 1 X
  let Y := X^(15/16:ℝ)
  have hH : 1≤H := modulusHeight_ge_one 1 (X^2)
  have hG : 1≤G := modulusHeight_ge_one 1 X
  have hY : 1≤Y := Real.one_le_rpow hX (by norm_num)
  have hH3 : 1≤H^3 := by calc
    (1:ℝ)=1^3 := by norm_num
    _ ≤ H^3 := by gcongr
  have hH3Y : 1≤H^3*Y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hH3) (sub_nonneg.mpr hY)]
  have hHcube : H^3≤8*G^3 := by
    have h := fixedPlane_modulusHeight_square_le 1 X hX
    calc
      H^3 ≤ (2*G)^3 := by gcongr
      _ = 8*G^3 := by ring
  have hraw := hcontour X (X^2) hX (by positivity)
  have hratio : X^2/(1+(X^2)^2)≤1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hsq : 1≤X^2 := by nlinarith [sq_nonneg (X-1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg X)]
  have hright : X^2/X^2=1 := div_self (by positivity)
  have hhor : 16*C*H^3*X^2/(1+(X^2)^2)≤16*C*H^3*Y := by
    calc
      _ = (16*C*H^3)*(X^2/(1+(X^2)^2)) := by ring
      _ ≤ (16*C*H^3)*1 := by gcongr
      _ ≤ (16*C*H^3)*Y := by gcongr
  have htail : 8*B*X^2/(X^2) ≤ 8*B*H^3*Y := by
    calc
      _ = 8*B*(X^2/X^2) := by ring
      _ = 8*B := by rw [hright,mul_one]
      _ ≤ (8*B)*(H^3*Y) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hH3Y (by positivity)
      _ = _ := by ring
  rw [principal_riesz_identity hX]
  calc
    _ ≤ (1/(2*Real.pi))*(4*Real.pi*C*H^3*Y +
      16*C*H^3*X^2/(1+(X^2)^2) + 8*B*X^2/(X^2)) := hraw
    _ ≤ (1/(2*Real.pi))*(4*Real.pi*C*H^3*Y + 16*C*H^3*Y + 8*B*H^3*Y) := by gcongr
    _ = (1/(2*Real.pi))*P*H^3*Y := by dsimp [P]; ring
    _ ≤ (1/(2*Real.pi))*P*(8*G^3)*Y := by gcongr
    _ = K*G^3*Y := by dsimp [K]; ring



noncomputable def rieszMain (X : ℝ) : ℂ :=
  ((X/2-1+1/(2*X):ℝ):ℂ)

lemma rieszMain_recovery {X delta : ℝ} (hX : 0<X) (hd : 0<delta) :
    ((((1+delta:ℝ):ℂ)*rieszMain ((1+delta)*X)-rieszMain X)/(delta:ℂ)) =
      ((X+delta*X/2-1:ℝ):ℂ) := by
  unfold rieszMain
  push_cast
  have hXc : (X:ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hdc : (delta:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hd1c : (1+(delta:ℂ)) ≠ 0 := by exact_mod_cast (show (1:ℝ)+delta≠0 by linarith)
  field_simp
  ring

/-- Actual conductor-one character sharp prefix, with principal main X. -/
theorem principal_sharp_fixed :
    ∃ K : ℝ, 0<K ∧ ∀ X : ℝ, 1≤X →
      ‖sharpSum principalCoeff X - (X:ℂ)‖ ≤
      K*(modulusHeight 1 X)^3*X^(31/32:ℝ) := by
  obtain ⟨K,hK,hR⟩ := principal_riesz_fixed
  refine ⟨33*K+6,by positivity,?_⟩
  intro X hX
  have hXp : 0<X := by linarith
  let delta : ℝ := X^(-(1/32):ℝ)
  let Y := (1+delta)*X
  let H := modulusHeight 1 X
  let P := X^(15/16:ℝ)
  let Q := X^(31/32:ℝ)
  have hd : 0<delta := Real.rpow_pos_of_pos hXp _
  have hd1 : delta≤1 := by
    simpa [delta,Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hX (show (-(1/32):ℝ)≤0 by norm_num)
  have hXY : X≤Y := by dsimp [Y]; nlinarith
  have hY : Y≤2*X := by dsimp [Y]; nlinarith
  have hY1 : 1≤Y := hX.trans hXY
  have hH : 1≤H := modulusHeight_ge_one 1 X
  have hH3 : 1≤H^3 := by calc
    (1:ℝ)=1^3 := by norm_num
    _≤H^3 := by gcongr
  have hP : 1≤P := Real.one_le_rpow hX (by norm_num)
  have hQ : 1≤Q := Real.one_le_rpow hX (by norm_num)
  have hHY : modulusHeight 1 Y≤2*H := fixedPlane_modulusHeight_double_le 1 X Y hX hXY hY
  have hHY0 := zero_le_one.trans (modulusHeight_ge_one 1 Y)
  have hPY : Y^(15/16:ℝ)≤2*P := by
    calc
      _ ≤ (2*X)^(15/16:ℝ) := Real.rpow_le_rpow (by linarith) hY (by norm_num)
      _ = 2^(15/16:ℝ)*P := by rw [Real.mul_rpow (by norm_num) hXp.le]
      _ ≤ 2*P := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
            (by norm_num : (15/16:ℝ)≤1)
  have hR1 : ‖rieszSum principalCoeff X-rieszMain X‖ ≤ K*H^3*P := hR X hX
  have hR2 : ‖rieszSum principalCoeff Y-rieszMain Y‖ ≤ 16*K*H^3*P := by
    calc
      _ ≤ K*(modulusHeight 1 Y)^3*Y^(15/16:ℝ) := hR Y hY1
      _ ≤ K*(2*H)^3*(2*P) := by gcongr
      _ = _ := by ring
  have hS := norm_rieszRecovery_sub_sharp principalCoeff
    (fun n _ => character_vonMangoldt_norm_le (1:DirichletCharacter ℂ 1) n) hX hd
  change ‖rieszRecovery principalCoeff X delta-sharpSum principalCoeff X‖ ≤
    (delta*X+1)*Real.log Y at hS
  have hdiv : P/delta=Q := by
    dsimp [P,delta,Q]
    rw [←Real.rpow_sub hXp]
    congr 1
    norm_num
  have hdeltaX : delta*X=Q := by
    dsimp [delta,Q]
    calc
      X^(-(1/32):ℝ)*X = X^(-(1/32):ℝ)*X^(1:ℝ) := by rw [Real.rpow_one]
      _ = X^(31/32:ℝ) := by rw [←Real.rpow_add hXp]; congr 1; norm_num
  have hlog : Real.log Y≤2*H := by
    have hp := Real.log_le_log (show 0<Y by linarith) (show Y≤Y+6 by linarith)
    have hh : Real.log Y ≤ modulusHeight 1 Y := by
      unfold modulusHeight
      rw [abs_of_nonneg (show 0≤Y by linarith)]
      norm_num
      exact hp
    exact hh.trans hHY
  have hH13 : H≤H^3 := by
    have hh : 1≤H^2 := by nlinarith [sq_nonneg (H-1)]
    calc
      H=H*1 := by ring
      _≤H*H^2 := by gcongr
      _=_ := by ring
  let M : ℂ := ((X+delta*X/2-1:ℝ):ℂ)
  have hrec : rieszRecovery principalCoeff X delta-M =
      ((((1+delta:ℝ):ℂ)*(rieszSum principalCoeff Y-rieszMain Y))-
        (rieszSum principalCoeff X-rieszMain X))/(delta:ℂ) := by
    rw [show M=((((1+delta:ℝ):ℂ)*rieszMain Y-rieszMain X)/(delta:ℂ)) by
      exact (rieszMain_recovery hXp hd).symm]
    unfold rieszRecovery
    change ((((1+delta:ℝ):ℂ)*rieszSum principalCoeff Y-rieszSum principalCoeff X)/(delta:ℂ))-
      _=_
    ring
  have hfirst : ‖rieszRecovery principalCoeff X delta-M‖≤33*K*H^3*Q := by
    rw [hrec,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
    calc
      _ ≤ (‖((1+delta:ℝ):ℂ)*(rieszSum principalCoeff Y-rieszMain Y)‖+
          ‖rieszSum principalCoeff X-rieszMain X‖)/delta := by gcongr; exact norm_sub_le _ _
      _ = ((1+delta)*‖rieszSum principalCoeff Y-rieszMain Y‖+
          ‖rieszSum principalCoeff X-rieszMain X‖)/delta := by
            rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
      _ ≤ (2*(16*K*H^3*P)+K*H^3*P)/delta := by gcongr; linarith
      _ = (33*K*H^3)*(P/delta) := by ring
      _ = _ := by rw [hdiv]
  have hlog0 : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hsecond : ‖sharpSum principalCoeff X-rieszRecovery principalCoeff X delta‖≤4*H^3*Q := by
    rw [norm_sub_rev]
    apply hS.trans
    rw [hdeltaX]
    calc
      _ ≤ (2*Q)*(2*H) := by gcongr; linarith
      _ = 4*H*Q := by ring
      _ ≤ _ := by gcongr
  have hthird : ‖M-(X:ℂ)‖≤2*H^3*Q := by
    have he : M-(X:ℂ)=((delta*X/2-1:ℝ):ℂ) := by dsimp [M]; push_cast; ring
    rw [he,Complex.norm_real,Real.norm_eq_abs,hdeltaX]
    have habs : |Q/2-1|≤2*Q := by rw [abs_le]; constructor <;> linarith
    apply habs.trans
    nlinarith [mul_nonneg (sub_nonneg.mpr hH3) (show 0≤Q by linarith)]
  calc
    ‖sharpSum principalCoeff X-(X:ℂ)‖ =
      ‖(sharpSum principalCoeff X-rieszRecovery principalCoeff X delta)+
        (rieszRecovery principalCoeff X delta-M)+(M-(X:ℂ))‖ := by congr 1; ring
    _ ≤ ‖sharpSum principalCoeff X-rieszRecovery principalCoeff X delta‖+
        ‖rieszRecovery principalCoeff X delta-M‖+‖M-(X:ℂ)‖ := by
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 4*H^3*Q+33*K*H^3*Q+2*H^3*Q := by gcongr
    _ = (33*K+6)*H^3*Q := by ring

end DotJac20261227.PrincipalFixed