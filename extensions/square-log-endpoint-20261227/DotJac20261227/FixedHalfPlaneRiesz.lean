import DotJac20261227.FixedHalfPlaneLogDerivative
import OAI.NumberTheory.Jacobsthal.Estimates.RecoveryScale

open scoped BigOperators _root_.Erdos970
open _root_.Set _root_.Complex _root_.MeasureTheory

namespace OAI.Erdos970.Erdos970Dependency.SiegelWalfisz

theorem fixedPlane_riesz_rectangle :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
      (chi : DirichletCharacter ℂ q), chi ≠ 1 →
      ∀ X sigma T : ℝ, 0 < X → 1 < sigma → sigma ≤ 2 → 0 < T →
      (∀ s ∈ Icc (15/16 : ℝ) sigma ×ℂ Icc (-T) T,
        DirichletCharacter.LFunction chi s ≠ 0 ∧
        ‖logDeriv (DirichletCharacter.LFunction chi) s‖ ≤ C*(modulusHeight q T)^3) ∧
      _root_.Erdos970.HolomorphicOn (characterRieszIntegrand chi X)
        (Icc (15/16 : ℝ) sigma ×ℂ Icc (-T) T) := by
  obtain ⟨C,hC,hstrip⟩ := fixedPlane_nonprincipal_logDerivative
  refine ⟨C,hC,?_⟩
  intro q _ chi hchi X sigma T hX _hs hs2 hT
  have hH := modulusHeight_ge_one q T
  have hHcube : modulusHeight q T ≤ (modulusHeight q T)^3 := by
    have hsq : 1 ≤ (modulusHeight q T)^2 := by nlinarith [sq_nonneg (modulusHeight q T - 1)]
    have hp := mul_le_mul_of_nonneg_left hsq (zero_le_one.trans hH)
    calc
      modulusHeight q T = modulusHeight q T * 1 := by ring
      _ ≤ modulusHeight q T * (modulusHeight q T)^2 := hp
      _ = (modulusHeight q T)^3 := by ring
  have hb : ∀ s ∈ Icc (15/16 : ℝ) sigma ×ℂ Icc (-T) T,
      DirichletCharacter.LFunction chi s ≠ 0 ∧
      ‖logDeriv (DirichletCharacter.LFunction chi) s‖ ≤ C*(modulusHeight q T)^3 := by
    intro s hmem
    have hr := (Complex.mem_reProdIm.mp hmem).1
    have hi := (Complex.mem_reProdIm.mp hmem).2
    have hn := OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re
      chi (show (7/8:ℝ)<s.re by linarith [hr.1]) (fun hpair => hchi hpair.1)
    have ht := modulusHeight_le_of_abs_le q T hT.le (abs_le.mpr hi)
    have hh := hstrip q chi hchi s.re s.im hr.1 (hr.2.trans hs2)
    simp only [Complex.re_add_im] at hh
    refine ⟨hn,?_⟩
    change ‖deriv (DirichletCharacter.LFunction chi) s /
      DirichletCharacter.LFunction chi s‖ ≤ _
    exact hh.trans (mul_le_mul_of_nonneg_left (ht.trans hHcube) hC.le)
  refine ⟨hb,?_⟩
  intro s hmem
  have hr := (Complex.mem_reProdIm.mp hmem).1.1
  exact (differentiableAt_characterRieszIntegrand chi hchi hX
    (show 0 < s.re by linarith) (hb s hmem).1).differentiableWithinAt

/-- The old finite contour formula, now at the fixed exponent 15/16. -/
theorem exists_fixedPlane_riesz_contour_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q), chi ≠ 1 →
      ∀ X sigma T : ℝ, 1 ≤ X → 1 < sigma → sigma ≤ 2 → 0 < T →
      ‖rieszSum (fun n:ℕ => chi n*(ArithmeticFunction.vonMangoldt n:ℂ)) X‖ ≤
        (1/(2*Real.pi)) *
          (4*Real.pi*C*(modulusHeight q T)^3*X^(15/16:ℝ) +
            16*C*(modulusHeight q T)^3*X^sigma/(1+T^2) +
            8*((sigma-1)⁻¹+B)*X^sigma/T) := by
  obtain ⟨C,hC,hrect⟩ := fixedPlane_riesz_rectangle
  obtain ⟨B,hB,htails⟩ := exists_uniform_riesz_right_tails
  refine ⟨C,hC,B,hB,?_⟩
  intro q _ chi hchi X sigma T hX hs hs2 hT
  have hXp : 0 < X := by linarith
  obtain ⟨hzero,hhol⟩ := hrect q chi hchi X sigma T hXp hs hs2 hT
  let left : ℝ := 15/16
  have hl : 1/2 ≤ left := by norm_num [left]
  have hlr : left ≤ sigma := by dsimp [left]; linarith
  have hlog : ∀ s ∈ Icc left sigma ×ℂ Icc (-T) T,
      ‖logDeriv (DirichletCharacter.LFunction chi) s‖ ≤ C*(modulusHeight q T)^3 :=
    fun s hmem => (hzero s hmem).2
  have hleft := riesz_left_edge_bound chi hXp hl hlr hT.le hC.le hlog hhol
  have hdown := riesz_horizontal_edge_bound chi (height := -T) hX hl hlr hs2 hT.le
    (by rw [abs_neg,abs_of_nonneg hT.le]) hC.le hlog hhol
  have hup := riesz_horizontal_edge_bound chi (height := T) hX hl hlr hs2 hT.le
    (abs_of_nonneg hT.le) hC.le hlog hhol
  obtain ⟨htlo,hthi⟩ := htails q chi hchi X sigma T hXp hs hT
  have hshift := norm_full_vertical_shift_le (characterRieszIntegrand chi X) left sigma T hlr hT.le
    hhol (integrable_characterRiesz_right chi hchi hs hXp)
  let E : ℝ := 4*Real.pi*C*(modulusHeight q T)^3*X^left +
    16*C*(modulusHeight q T)^3*X^sigma/(1+T^2) + 8*((sigma-1)⁻¹+B)*X^sigma/T
  have hfull : ‖_root_.Erdos970.VerticalIntegral (characterRieszIntegrand chi X) sigma‖ ≤ E := by
    have hp := add_le_add (add_le_add (add_le_add (add_le_add htlo hleft) hdown) hup) hthi
    apply (hshift.trans hp).trans_eq
    dsimp only [E,left]
    ring
  rw [finite_riesz_eq_integrand chi hs hXp,norm_mul,norm_mellinFactor,
    ← norm_verticalIntegral_eq (characterRieszIntegrand chi X) sigma]
  exact mul_le_mul_of_nonneg_left hfull (by positivity)

end OAI.Erdos970.Erdos970Dependency.SiegelWalfisz
