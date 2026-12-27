import DotJac20261227.FixedHalfPlaneRiesz

open Complex

namespace OAI.Erdos970.Erdos970Dependency.SiegelWalfisz

theorem fixedPlane_modulusHeight_square_le (q : ℕ) [NeZero q] (X : ℝ) (hX : 1 ≤ X) :
    modulusHeight q (X^2) ≤ 2 * modulusHeight q X := by
  have hX0 : 0 ≤ X := by linarith
  have hu : Real.log (X^2+6) ≤ Real.log ((X+6)^2) :=
    Real.log_le_log (by positivity) (by nlinarith)
  rw [Real.log_pow] at hu
  have hq : 0 ≤ Real.log (q:ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  unfold modulusHeight
  rw [abs_of_nonneg (sq_nonneg X), abs_of_nonneg hX0]
  push_cast at hu
  linarith

/-- Choosing T=X² removes the right tails without any log-density input. -/
theorem fixedPlane_nonprincipal_riesz :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q]
      (chi : DirichletCharacter ℂ q), chi ≠ 1 → ∀ X : ℝ, 1 ≤ X →
      ‖rieszSum (fun n:ℕ => chi n*(ArithmeticFunction.vonMangoldt n:ℂ)) X‖ ≤
        K*(modulusHeight q X)^3*X^(15/16:ℝ) := by
  obtain ⟨C,hC,B,hB,hcontour⟩ := exists_fixedPlane_riesz_contour_bound
  let P : ℝ := 4*Real.pi*C + 16*C + 8*(1+B)
  let K : ℝ := (1/(2*Real.pi))*P*8
  refine ⟨K, by dsimp [K,P]; positivity, ?_⟩
  intro q _ chi hchi X hX
  have hXp : 0 < X := by linarith
  let H := modulusHeight q (X^2)
  let G := modulusHeight q X
  let Y := X^(15/16:ℝ)
  have hH : 1 ≤ H := modulusHeight_ge_one q (X^2)
  have hG : 1 ≤ G := modulusHeight_ge_one q X
  have hHp : 0 ≤ H := by linarith
  have hY : 1 ≤ Y := Real.one_le_rpow hX (by norm_num)
  have hYp : 0 ≤ Y := by linarith
  have hH3 : 1 ≤ H^3 := by
    calc
      (1:ℝ) = 1^3 := by norm_num
      _ ≤ H^3 := by gcongr
  have hH3Y : 1 ≤ H^3*Y := by nlinarith [mul_nonneg (sub_nonneg.mpr hH3) (sub_nonneg.mpr hY)]
  have hHcube : H^3 ≤ 8*G^3 := by
    have h := fixedPlane_modulusHeight_square_le q X hX
    calc
      H^3 ≤ (2*G)^3 := by gcongr
      _ = 8*G^3 := by ring
  have hraw := hcontour q chi hchi X 2 (X^2) hX (by norm_num) le_rfl (by positivity)
  rw [Real.rpow_two] at hraw
  norm_num at hraw
  have hratio : X^2/(1+(X^2)^2) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hsq : 1 ≤ X^2 := by nlinarith [sq_nonneg (X-1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg X)]
  have hright : X^2/X^2 = 1 := div_self (by positivity)
  have hhor : 16*C*H^3*X^2/(1+(X^2)^2) ≤ 16*C*H^3*Y := by
    calc
      _ = (16*C*H^3)*(X^2/(1+(X^2)^2)) := by ring
      _ ≤ (16*C*H^3)*1 := by gcongr
      _ ≤ (16*C*H^3)*Y := by gcongr
  have htail : 8*(1+B)*X^2/(X^2) ≤ 8*(1+B)*H^3*Y := by
    calc
      _ = (8*(1+B))*(X^2/X^2) := by ring
      _ = 8*(1+B) := by rw [hright,mul_one]
      _ ≤ (8*(1+B))*(H^3*Y) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hH3Y (by positivity)
      _ = _ := by ring
  change ‖rieszSum (fun n:ℕ => chi n*(ArithmeticFunction.vonMangoldt n:ℂ)) X‖ ≤
    K*G^3*Y
  calc
    _ ≤ (1/(2*Real.pi))*(4*Real.pi*C*H^3*Y +
        16*C*H^3*X^2/(1+(X^2)^2) + 8*(1+B)*X^2/(X^2)) := by
          simpa [H,Y,add_comm] using hraw
    _ ≤ (1/(2*Real.pi))*(4*Real.pi*C*H^3*Y +
        16*C*H^3*Y + 8*(1+B)*H^3*Y) := by gcongr
    _ = (1/(2*Real.pi))*P*H^3*Y := by dsimp [P]; ring
    _ ≤ (1/(2*Real.pi))*P*(8*G^3)*Y := by gcongr
    _ = K*G^3*Y := by dsimp [K]; ring

theorem fixedPlane_modulusHeight_double_le (q : ℕ) [NeZero q] (X Y : ℝ)
    (hX : 1 ≤ X) (hXY : X ≤ Y) (hY : Y ≤ 2*X) :
    modulusHeight q Y ≤ 2*modulusHeight q X := by
  have hXp : 0 < X := by linarith
  have hYp : 0 < Y := by linarith
  have hu : Real.log (Y+6) ≤ Real.log ((X+6)^2) :=
    Real.log_le_log (by positivity) (by nlinarith)
  rw [Real.log_pow] at hu
  have hq : 0 ≤ Real.log (q:ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  unfold modulusHeight
  rw [abs_of_nonneg hYp.le, abs_of_nonneg hXp.le]
  push_cast at hu
  linarith

/-- The absolute nonprincipal sharp estimate with exponent 31/32. -/
theorem fixedPlane_nonprincipal_sharp :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q]
      (chi : DirichletCharacter ℂ q), chi ≠ 1 → ∀ X : ℝ, 1 ≤ X →
      ‖sharpSum (fun n:ℕ => chi n*(ArithmeticFunction.vonMangoldt n:ℂ)) X‖ ≤
        K*(modulusHeight q X)^3*X^(31/32:ℝ) := by
  obtain ⟨K,hK,hR⟩ := fixedPlane_nonprincipal_riesz
  refine ⟨33*K+4,by positivity,?_⟩
  intro q _ chi hchi X hX
  have hXp : 0 < X := by linarith
  let f : ℕ → ℂ := fun n => chi n*(ArithmeticFunction.vonMangoldt n:ℂ)
  let delta : ℝ := X^(-(1/32):ℝ)
  let Y := (1+delta)*X
  let H := modulusHeight q X
  let P := X^(15/16:ℝ)
  let Q := X^(31/32:ℝ)
  have hd : 0 < delta := Real.rpow_pos_of_pos hXp _
  have hd1 : delta ≤ 1 := by
    simpa [delta, Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hX (show (-(1/32):ℝ) ≤ 0 by norm_num)
  have hXY : X ≤ Y := by dsimp [Y]; nlinarith
  have hY : Y ≤ 2*X := by dsimp [Y]; nlinarith
  have hY1 : 1 ≤ Y := hX.trans hXY
  have hH : 1 ≤ H := modulusHeight_ge_one q X
  have hH0 : 0 ≤ H := by linarith
  have hH3 : 1 ≤ H^3 := by
    calc
      (1:ℝ) = 1^3 := by norm_num
      _ ≤ H^3 := by gcongr
  have hP : 1 ≤ P := Real.one_le_rpow hX (by norm_num)
  have hQ : 1 ≤ Q := Real.one_le_rpow hX (by norm_num)
  have hHY : modulusHeight q Y ≤ 2*H := fixedPlane_modulusHeight_double_le q X Y hX hXY hY
  have hHY0 := zero_le_one.trans (modulusHeight_ge_one q Y)
  have hPY : Y^(15/16:ℝ) ≤ 2*P := by
    calc
      _ ≤ (2*X)^(15/16:ℝ) := Real.rpow_le_rpow (by linarith) hY (by norm_num)
      _ = 2^(15/16:ℝ)*P := by rw [Real.mul_rpow (by norm_num) hXp.le]
      _ ≤ 2*P := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
            (by norm_num : (15/16:ℝ)≤1)
  have hR1 : ‖rieszSum f X‖ ≤ K*H^3*P := hR q chi hchi X hX
  have hR2 : ‖rieszSum f Y‖ ≤ 16*K*H^3*P := by
    calc
      _ ≤ K*(modulusHeight q Y)^3*Y^(15/16:ℝ) := hR q chi hchi Y hY1
      _ ≤ K*(2*H)^3*(2*P) := by gcongr
      _ = _ := by ring
  have hS := sharpSum_norm_le_riesz f (fun n _ => character_vonMangoldt_norm_le chi n) hX hd
  change ‖sharpSum f X‖ ≤ ((1+delta)*‖rieszSum f Y‖+‖rieszSum f X‖)/delta +
          (delta*X+1)*Real.log Y at hS
  have hdiv : P/delta = Q := by
    dsimp [P,delta,Q]
    rw [←Real.rpow_sub hXp]
    congr 1
    norm_num
  have hdeltaX : delta*X = Q := by
    dsimp [delta,Q]
    calc
      X^(-(1/32):ℝ)*X = X^(-(1/32):ℝ)*X^(1:ℝ) := by rw [Real.rpow_one]
      _ = X^(31/32:ℝ) := by rw [←Real.rpow_add hXp]; congr 1; norm_num
  have hlog : Real.log Y ≤ 2*H := by
    have hq : 0 ≤ Real.log (q:ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
    have hp := Real.log_le_log (show 0<Y by linarith) (show Y≤Y+6 by linarith)
    have hh : Real.log Y ≤ modulusHeight q Y := by
      unfold modulusHeight
      rw [abs_of_nonneg (show 0≤Y by linarith)]
      linarith
    exact hh.trans hHY
  have hH13 : H ≤ H^3 := by
    have hh : 1 ≤ H^2 := by nlinarith [sq_nonneg (H-1)]
    calc
      H = H*1 := by ring
      _ ≤ H*H^2 := by gcongr
      _ = _ := by ring
  have hlog0 : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hfirst : ((1+delta)*‖rieszSum f Y‖+‖rieszSum f X‖)/delta ≤ 33*K*H^3*Q := by
    calc
      _ ≤ (2*(16*K*H^3*P)+K*H^3*P)/delta := by gcongr; linarith
      _ = (33*K*H^3)*(P/delta) := by ring
      _ = _ := by rw [hdiv]
  have hsecond : (delta*X+1)*Real.log Y ≤ 4*H^3*Q := by
    rw [hdeltaX]
    calc
      _ ≤ (2*Q)*(2*H) := by gcongr; linarith
      _ = 4*H*Q := by ring
      _ ≤ _ := by gcongr
  exact (hS.trans (add_le_add hfirst hsecond)).trans_eq (by ring)

end OAI.Erdos970.Erdos970Dependency.SiegelWalfisz
