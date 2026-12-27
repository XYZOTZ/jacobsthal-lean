import DotJac20261227.FixedHalfPlanePrincipalSharp
import OAI.NumberTheory.Jacobsthal.Primes.PrincipalPrimePowers
import OAI.NumberTheory.Jacobsthal.Sieve.ResidueSqrtSplit

open scoped BigOperators
open Complex

namespace OAI.Erdos970.Erdos970Dependency.SiegelWalfisz

theorem fixedPlane_principal_all_moduli :
    ∃ K : ℝ, 0<K ∧ ∀ (q : ℕ) [NeZero q] (X : ℝ), 1≤X →
      ‖sharpSum (fun n:ℕ => (1:DirichletCharacter ℂ q) n*
          (ArithmeticFunction.vonMangoldt n:ℂ)) X-(X:ℂ)‖ ≤
      K*(modulusHeight q X)^3*X^(31/32:ℝ) := by
  obtain ⟨K,hK,hmain⟩ := DotJac20261227.PrincipalFixed.principal_sharp_fixed
  refine ⟨K+(Real.log 2)⁻¹,by positivity,?_⟩
  intro q _ X hX
  let H := modulusHeight q X
  let Q := X^(31/32:ℝ)
  let f : ℕ→ℂ := fun n => (1:DirichletCharacter ℂ q) n*(ArithmeticFunction.vonMangoldt n:ℂ)
  let g : ℕ→ℂ := fun n => (ArithmeticFunction.vonMangoldt n:ℂ)
  have hXp : 0<X := by linarith
  have hq : 0≤Real.log (q:ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hLX : 0≤Real.log X := Real.log_nonneg hX
  have hL2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hH : 1≤H := modulusHeight_ge_one q X
  have hQ : 1≤Q := Real.one_le_rpow hX (by norm_num)
  have hqH : Real.log (q:ℝ)≤H := by
    unfold H modulusHeight
    have h : 0≤Real.log (|X|+6) := Real.log_nonneg (by linarith [abs_nonneg X])
    linarith
  have hXH : Real.log X≤H := by
    unfold H modulusHeight
    have h := Real.log_le_log hXp (show X≤|X|+6 by linarith [le_abs_self X])
    linarith
  have hH1 : modulusHeight 1 X≤H := by unfold H modulusHeight; norm_num; linarith
  have hH10 : 0 ≤ modulusHeight 1 X := zero_le_one.trans (modulusHeight_ge_one 1 X)
  have hq1 := norm_principal_sharp_difference_real 1 hX
  have hEq : sharpSum DotJac20261227.PrincipalFixed.principalCoeff X=sharpSum g X := by
    have hzero : ‖sharpSum DotJac20261227.PrincipalFixed.principalCoeff X-sharpSum g X‖=0 := by
      apply le_antisymm _ (norm_nonneg _)
      change ‖sharpSum (fun n : ℕ => (1:DirichletCharacter ℂ 1) n*
        (ArithmeticFunction.vonMangoldt n:ℂ)) X -
        sharpSum (fun n : ℕ => (ArithmeticFunction.vonMangoldt n:ℂ)) X‖ ≤ 0
      simpa only [Nat.cast_one,Real.log_one,mul_zero] using hq1
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  have hg : ‖sharpSum g X-(X:ℂ)‖≤K*H^3*Q := by
    rw [←hEq]
    calc
      _≤K*(modulusHeight 1 X)^3*Q := hmain X hX
      _≤_ := by gcongr
  have hH2 : H^2≤H^3 := by
    calc
      H^2=H^2*1 := by ring
      _≤H^2*H := by gcongr
      _=_ := by ring
  have hf : ‖sharpSum f X-sharpSum g X‖≤(Real.log 2)⁻¹*H^3*Q := by
    calc
      _≤Real.log X/Real.log 2*Real.log (q:ℝ) := norm_principal_sharp_difference_real q hX
      _≤H/Real.log 2*H := by gcongr
      _=(Real.log 2)⁻¹*H^2 := by ring
      _≤(Real.log 2)⁻¹*H^3 := by gcongr
      _≤_ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hQ (by positivity)
  change ‖sharpSum f X-(X:ℂ)‖≤_
  calc
    _ = ‖(sharpSum f X-sharpSum g X)+(sharpSum g X-(X:ℂ))‖ := by congr 1; ring
    _ ≤ ‖sharpSum f X-sharpSum g X‖+‖sharpSum g X-(X:ℂ)‖ := norm_add_le _ _
    _ ≤ (Real.log 2)⁻¹*H^3*Q+K*H^3*Q := add_le_add hf hg
    _ = _ := by ring

theorem fixedPlane_all_character_sharp :
    ∃ K : ℝ, 0<K ∧ ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q)
      (X : ℝ), 1≤X →
      ‖sharpSum (fun n:ℕ => chi n*(ArithmeticFunction.vonMangoldt n:ℂ)) X -
        (if chi=1 then (X:ℂ) else 0)‖ ≤ K*(modulusHeight q X)^3*X^(31/32:ℝ) := by
  obtain ⟨A,hA,hA'⟩ := fixedPlane_nonprincipal_sharp
  obtain ⟨B,hB,hB'⟩ := fixedPlane_principal_all_moduli
  refine ⟨max A B,lt_of_lt_of_le hA (le_max_left _ _),?_⟩
  intro q _ chi X hX
  have hH := modulusHeight_ge_one q X
  have hH0 : 0 ≤ modulusHeight q X := zero_le_one.trans hH
  have hQ0 : 0 ≤ X^(31/32:ℝ) := Real.rpow_nonneg (by linarith) _
  by_cases hchi : chi=1
  · subst chi
    rw [ite_eq_left rfl]
    exact (hB' q X hX).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right A B) (pow_nonneg hH0 3)) hQ0)
  · rw [ite_eq_right hchi,sub_zero]
    exact (hA' q chi hchi X hX).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left A B) (pow_nonneg hH0 3)) hQ0)

/-- Prefix θ in every reduced residue class: a fixed power saving, no
restriction on the modulus. All analytic input is the imported fixed 7/8
nonvanishing theorem, along with the audited existing contour machinery. -/
theorem fixedPlane_residueTheta_error :
    ∃ K : ℝ, 0<K ∧ ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a →
      ∀ X : ℝ, 1≤X →
      |residueTheta a X-X/(q.totient:ℝ)|≤
        K*(modulusHeight q X)^3*X^(31/32:ℝ) := by
  obtain ⟨K,hK,hsharp⟩ := fixedPlane_all_character_sharp
  refine ⟨K+2,by positivity,?_⟩
  intro q _ a ha X hX
  let H := modulusHeight q X
  let Q := X^(31/32:ℝ)
  have hH : 1≤H := modulusHeight_ge_one q X
  have hH3 : H≤H^3 := by
    have h2 : 1≤H^2 := by nlinarith [sq_nonneg (H-1)]
    calc
      H=H*1 := by ring
      _≤H*H^2 := by gcongr
      _=_ := by ring
  have hpsic := residuePsi_error_le a ha X (K*H^3*Q)
    (fun chi => hsharp q chi X hX)
  have hpsi : |residuePsi a X-X/(q.totient:ℝ)|≤K*H^3*Q := by
    have hcast : ((residuePsi a X-X/(q.totient:ℝ):ℝ):ℂ) =
        (residuePsi a X:ℂ)-(X:ℂ)/(q.totient:ℂ) := by push_cast; rfl
    rw [←hcast,Complex.norm_real,Real.norm_eq_abs] at hpsic
    exact hpsic
  have hdiff := residuePsi_sub_theta_bounds a X
  have hC := Chebyshev.psi_sub_theta_le hX
  have hXp : 0<X := by linarith
  have hLX : 0≤Real.log X := Real.log_nonneg hX
  have hq : 0≤Real.log (q:ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hXH : Real.log X≤H := by
    unfold H modulusHeight
    have h := Real.log_le_log hXp (show X≤|X|+6 by linarith [le_abs_self X])
    linarith
  have hSQ : Real.sqrt X≤Q := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have hD : residuePsi a X-residueTheta a X ≤ 2*H^3*Q :=
    (hdiff.2.trans hC).trans (by
      calc
        _ ≤ 2*Q*H := by gcongr
        _ = 2*H*Q := by ring
        _ ≤ _ := by gcongr)
  calc
    _ = |(residueTheta a X-residuePsi a X)+(residuePsi a X-X/(q.totient:ℝ))| := by congr 1; ring
    _ ≤ |residueTheta a X-residuePsi a X|+|residuePsi a X-X/(q.totient:ℝ)| := abs_add_le _ _
    _ ≤ 2*H^3*Q+K*H^3*Q := by
      rw [abs_sub_comm,abs_of_nonneg hdiff.1]
      exact add_le_add hD hpsi
    _ = _ := by ring

end OAI.Erdos970.Erdos970Dependency.SiegelWalfisz
