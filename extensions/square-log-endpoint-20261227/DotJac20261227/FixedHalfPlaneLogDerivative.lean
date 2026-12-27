import OAI.NumberTheory.DirichletL.Nonvanishing
import OAI.NumberTheory.Jacobsthal.Estimates.LocalZeroMass

open scoped BigOperators
open Complex

namespace OAI.Erdos970.Erdos970Dependency.SiegelWalfisz

/-- The fixed half-plane theorem pushes every normalized local zero to the
left of -17/20, uniformly in the modulus and the height. -/
theorem fixedPlane_normalized_zero_re {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1)
    (t : ℝ) (rho : ℂ)
    (hz : DirichletCharacter.LFunction chi (dirichletDiskPoint t rho) = 0) :
    rho.re ≤ -(17/20 : ℝ) := by
  have hs : (dirichletDiskPoint t rho).re ≤ (7/8 : ℝ) := by
    by_contra! h
    exact (OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re
      chi h (fun hpair => hchi hpair.1)) hz
  norm_num [dirichletDiskPoint, dirichletCenter, Complex.add_re, Complex.mul_re] at hs
  linarith

/-- Uniform logarithmic-derivative bound on the actual fixed strip, using
the existing local mass and logarithmic derivative estimates. -/
theorem fixedPlane_nonprincipal_logDerivative :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
      (chi : DirichletCharacter ℂ q), chi ≠ 1 →
      ∀ (sigma t : ℝ), (15/16 : ℝ) ≤ sigma → sigma ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction chi) (sigma + (t : ℂ) * I) /
        DirichletCharacter.LFunction chi (sigma + (t : ℂ) * I)‖
        ≤ C * modulusHeight q t := by
  classical
  obtain ⟨C,hC,hglobal⟩ := uniform_local_zero_estimates
  refine ⟨(41 : ℝ)*C, by positivity, ?_⟩
  intro q inst chi hchi sigma t hlow hhigh
  let w : ℂ := (((2/5 : ℝ)*(sigma-3) : ℝ) : ℂ)
  have hw_re : w.re = (2/5 : ℝ)*(sigma-3) := by simp [w]
  have hw_norm : ‖w‖ ≤ (17/20 : ℝ) := by
    change ‖((((2/5 : ℝ)*(sigma-3) : ℝ):ℂ))‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hw_point : dirichletDiskPoint t w = (sigma : ℂ) + (t : ℂ)*I := by
    simp only [dirichletDiskPoint, dirichletCenter, w]
    push_cast
    ring
  have hne : DirichletCharacter.LFunction chi (dirichletDiskPoint t w) ≠ 0 := by
    apply OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re chi
    · rw [hw_point]
      norm_num [Complex.add_re, Complex.mul_re]
      linarith
    · exact fun hpair => hchi hpair.1
  obtain ⟨S,hS,hmass,happrox⟩ := hglobal q chi hchi t
  have hsep (rho : ℂ) (hrho : rho ∈ S) : (1/40 : ℝ) ≤ ‖w-rho‖ := by
    have hr := fixedPlane_normalized_zero_re chi hchi t rho ((hS rho).mp hrho).2
    have hreal : (1/40 : ℝ) ≤ (w-rho).re := by
      rw [Complex.sub_re, hw_re]
      linarith
    calc
      (1/40 : ℝ) ≤ (w-rho).re := hreal
      _ ≤ |(w-rho).re| := le_abs_self _
      _ ≤ ‖w-rho‖ := Complex.abs_re_le_norm _
  let n (rho : ℂ) := (analyticOrderAt (normalizedDirichlet chi t) rho).toNat
  have hterm (rho : ℂ) (hρ : rho ∈ S) :
      ‖(n rho : ℂ)/(w-rho)‖ ≤ 40*(n rho : ℝ) := by
    have hs := hsep rho hρ
    have hs0 : 0 < ‖w-rho‖ := by linarith
    rw [norm_div, Complex.norm_natCast]
    apply (div_le_iff₀ hs0).mpr
    calc
      (n rho : ℝ) = (40*(n rho : ℝ))*(1/40 : ℝ) := by ring
      _ ≤ (40*(n rho : ℝ))*‖w-rho‖ := by gcongr
  have hsum : ‖∑ rho ∈ S, (n rho : ℂ)/(w-rho)‖ ≤ 40*C*modulusHeight q t := by
    calc
      _ ≤ ∑ rho ∈ S, ‖(n rho : ℂ)/(w-rho)‖ := norm_sum_le _ _
      _ ≤ ∑ rho ∈ S, 40*(n rho : ℝ) := Finset.sum_le_sum hterm
      _ = 40 * ∑ rho ∈ S, (n rho : ℝ) := by rw [Finset.mul_sum]
      _ ≤ 40*C*modulusHeight q t := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hmass (by norm_num)
  let z := deriv (DirichletCharacter.LFunction chi) (dirichletDiskPoint t w) /
      DirichletCharacter.LFunction chi (dirichletDiskPoint t w)
  have happ : ‖(5/2 : ℂ)*z - ∑ rho ∈ S, (n rho : ℂ)/(w-rho)‖ ≤
      C*modulusHeight q t := happrox w hw_norm hne
  have hbound : ‖(5/2 : ℂ)*z‖ ≤ (41*C)*modulusHeight q t := by
    calc
      _ = ‖((5/2 : ℂ)*z - ∑ rho ∈ S, (n rho : ℂ)/(w-rho)) +
            ∑ rho ∈ S, (n rho : ℂ)/(w-rho)‖ := by rw [sub_add_cancel]
      _ ≤ ‖(5/2 : ℂ)*z - ∑ rho ∈ S, (n rho : ℂ)/(w-rho)‖ +
            ‖∑ rho ∈ S, (n rho : ℂ)/(w-rho)‖ := norm_add_le _ _
      _ ≤ C*modulusHeight q t + 40*C*modulusHeight q t := add_le_add happ hsum
      _ = (41*C)*modulusHeight q t := by ring
  rw [norm_mul] at hbound
  have hnorm : ‖(5/2 : ℂ)‖ = (5/2 : ℝ) := by norm_num
  rw [hnorm] at hbound
  rw [←hw_point]
  change ‖z‖ ≤ 41*C*modulusHeight q t
  linarith [norm_nonneg z]

end OAI.Erdos970.Erdos970Dependency.SiegelWalfisz
