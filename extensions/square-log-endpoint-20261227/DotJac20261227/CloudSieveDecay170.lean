import DotJac20261227.CloudBaseSieve170
import DotJac20261227.CloudSieveScalar170
import DotJac20261227.DayTrueLocalLoss170
import DotJac20261227.DayCutoffs170
import OAI.NumberTheory.Jacobsthal.Analysis.WeightFutureIntegrals

open Finset Real JacobsthalQueue.Cell JacobsthalQueue.FinalBridge226
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open LinearSieveFunctions BuchstabBridge NormalizedDeficits
open DotJac20261227.DayOuter1893 DotJac20261227.DayOuterModel170 DotJac20261227.DayTrueLocalLoss170
open DotJac20261227.CloudBaseSieve170
open scoped BigOperators

namespace DotJac20261227.CloudSieveDecay170
noncomputable section

/-- Both exact linear-sieve functions approach 1 exponentially, using the
pinned *positive* deficits and Dickman exponential majorant. The extended
even root function agrees with the ordinary one in this actual high range. -/
theorem kindF_exp_decay :
    ∃ C T : ℝ, 0<C ∧ 3≤T ∧ ∀ s : ℝ, T ≤ s → ∀ e : Bool,
      (|kindF e s-1|≤C*Real.exp (-s)) := by
  obtain ⟨C,T,hC,hT,H⟩ := CloudSieveScalar170.ordinary_exp_decay
  refine ⟨C,T,hC,hT,?_⟩
  intro s hs e
  cases e
  · exact (H s hs).1
  · change |extendedEven s-1|≤_
    rw [ordinary_at_even (by linarith)]
    exact (H s hs).2
/-- The *literal* normalization κ/a in (1887) equals the true product
ratio V(U)/V(w₀). -/
theorem reference_identity (v u w₀ R : ℝ) (e:Bool) (hv:0<v) :
    C (beta E v (Nat.primesLE ⌊w₀⌋₊)) (kindF e) R (beta E v (Nat.primesLE ⌊u⌋₊)) =
      (V u/V w₀)*kindF e (R/(beta E v (Nat.primesLE ⌊u⌋₊))) := by
  unfold C
  have hu:= (V_positive u).ne'
  have hw:= (V_positive w₀).ne'
  change (1/(E*v*V w₀))*(kindF e (R/(beta E v (Nat.primesLE ⌊u⌋₊)))/(1/(E*v*V u))) = _
  field_simp [E_pos.ne',hv.ne',hu,hw]

theorem actual_mass_identity (Y:ℕ) (sel:Finset ℕ) (w₀:ℝ) :
    mass ((Y:ℝ)*V w₀) sel = ((Y:ℝ)/(∏ p∈sel,p:ℕ))*V w₀ := by
  unfold mass
  simp only [Nat.cast_prod]
  ring

/-- Exact conversion of a true pinned relative error into the original
A_d/M_d normalized error. -/
theorem normalized_base_relative (Y:ℕ) (sel:Finset ℕ) (a:ℕ→ℤ) (u w₀:ℝ)
    (hu:2≤u) (hY:0<Y) (hsel:∀ p∈sel,p.Prime ∧ u<(p:ℝ)) :
    let d : ℕ := ∏ p∈sel,p
    let J : ℝ := (Y:ℝ)/d
    960048≤Real.log J/Real.log u →
    (|base Y sel (Nat.primesLE ⌊u⌋₊) a/mass ((Y:ℝ)*V w₀) sel - V u/V w₀|≤
      (V u/V w₀)*(3*Real.exp (-(Real.log J/Real.log u)/192))) := by
  dsimp only
  intro hratio
  let d : ℕ := ∏ p∈sel,p
  let J : ℝ := (Y:ℝ)/d
  have hd : 0<d := Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr
    (fun p hp=>(hsel p hp).1.ne_zero))
  have hj : 0<J := div_pos (by exact_mod_cast hY) (by exact_mod_cast hd)
  have hU := V_positive u
  have hW := V_positive w₀
  have hp := div_pos hU hW
  rw [actual_mass_identity]
  change |base Y sel _ a/(J*V w₀)-V u/V w₀|≤_
  calc
    _ = |(V u/V w₀)*(base Y sel _ a/(J*V u)-1)| := by
      congr 1
      field_simp [hj.ne',hU.ne',hW.ne']
    _ = (V u/V w₀)*|base Y sel _ a/(J*V u)-1| := by rw [abs_mul,abs_of_pos hp]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (relative_actual_base Y sel a u hu hY hsel hratio) hp.le

/-- Source (1894) in the actual A_d/M_d normalization. -/
theorem normalized_base_upper :
    ∃ C u₀:ℝ,0<C ∧ 2≤u₀ ∧ ∀ u:ℝ,u₀≤u→∀ (Y:ℕ) (sel:Finset ℕ) (a:ℕ→ℤ) (w₀:ℝ),
    let d : ℕ := ∏ p∈sel,p
    let J : ℝ := (Y:ℝ)/d
    0<Y → (∀ p∈sel,p.Prime ∧ u<(p:ℝ)) → (9/10:ℝ)≤Real.log J/Real.log u →
    base Y sel (Nat.primesLE ⌊u⌋₊) a/mass ((Y:ℝ)*V w₀) sel≤C*(V u/V w₀) := by
  obtain ⟨C,u₀,hC,hu₀,h⟩ := upper_actual_base
  refine ⟨C,u₀,hC,hu₀,?_⟩
  intro u hu Y sel a w₀
  dsimp only
  intro hY hsel hratio
  let d : ℕ := ∏ p∈sel,p
  let J : ℝ := (Y:ℝ)/d
  have hd : 0<d := Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr
    (fun p hp=>(hsel p hp).1.ne_zero))
  have hj : 0<J := div_pos (by exact_mod_cast hY) (by exact_mod_cast hd)
  have hW := V_positive w₀
  rw [actual_mass_identity]
  apply (div_le_iff₀ (mul_pos hj hW)).mpr
  calc
    _≤C*J*V u := h u hu Y sel a hY hsel hratio
    _=C*(V u/V w₀)*(J*V w₀) := by field_simp [hW.ne']

/-- Uniform local positive-part defect of the *actual* outer recursion.
The two high-ratio inputs are the true J/U and R/β(U) ratios; no artificial
constant density or node defect is postulated. -/
theorem local_defect_high :
    ∃ C T:ℝ,0<C ∧ 3≤T ∧ ∀ (Y:ℕ) (sel Q:Finset ℕ) (a:ℕ→ℤ) (u v w₀:ℝ)
      (R:StateRef) (e:Bool),
    let d : ℕ := ∏ p∈sel,p
    let J : ℝ := (Y:ℝ)/d
    let βU := beta E v (Nat.primesLE ⌊u⌋₊)
    let ρ := V u/V w₀
    2≤u → 0<v → 0<Y → (∀ p∈sel,p.Prime ∧ u<(p:ℝ)) →
    960048≤Real.log J/Real.log u → T≤R sel Q e/βU →
    localDefect Y ((Y:ℝ)*V w₀) E v (beta E v (Nat.primesLE ⌊w₀⌋₊))
      sel (Nat.primesLE ⌊u⌋₊) Q a R e ≤
      ρ*(3*Real.exp (-(Real.log J/Real.log u)/192)+C*Real.exp (-(R sel Q e/βU))) := by
  obtain ⟨C,T,hC,hT,hdec⟩ := kindF_exp_decay
  refine ⟨C,T,hC,hT,?_⟩
  intro Y sel Q a u v w₀ R e
  dsimp only
  intro hu hv hY hsel hlen hs
  let d : ℕ := ∏ p∈sel,p
  let J : ℝ := (Y:ℝ)/d
  let βU := beta E v (Nat.primesLE ⌊u⌋₊)
  let ρ := V u/V w₀
  let N := base Y sel (Nat.primesLE ⌊u⌋₊) a/mass ((Y:ℝ)*V w₀) sel
  let K := C -- local constant, not reference function
  let F0 := JacobsthalQueue.Cell.C (beta E v (Nat.primesLE ⌊w₀⌋₊)) (kindF e) (R sel Q e) βU
  let ε := ρ*(3*Real.exp (-(Real.log J/Real.log u)/192)+K*Real.exp (-(R sel Q e/βU)))
  have hρ : 0<ρ := div_pos (V_positive u) (V_positive w₀)
  have hN : |N-ρ|≤ρ*(3*Real.exp (-(Real.log J/Real.log u)/192)) :=
    normalized_base_relative Y sel a u w₀ hu hY hsel hlen
  have hF : |F0-ρ|≤ρ*(K*Real.exp (-(R sel Q e/βU))) := by
    dsimp only [F0]
    rw [reference_identity v u w₀ _ e hv]
    change |ρ*kindF e (R sel Q e/βU)-ρ|≤_
    rw [show ρ*kindF e (R sel Q e/βU)-ρ=ρ*(kindF e (R sel Q e/βU)-1) by ring,
      abs_mul,abs_of_pos hρ]
    exact mul_le_mul_of_nonneg_left (hdec _ hs e) hρ.le
  have he : 0≤ε := by dsimp [ε,K]; positivity
  have hF' := abs_le.mp hF
  have hN' := abs_le.mp hN
  change (if e then max 0 (F0-N) else max 0 (N-F0))≤ε
  cases e <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    apply max_le he <;> dsimp [ε] <;> nlinarith only [hF'.1,hF'.2,hN'.1,hN'.2]

#print axioms kindF_exp_decay
#print axioms reference_identity
#print axioms actual_mass_identity
#print axioms normalized_base_relative
#print axioms normalized_base_upper
#print axioms local_defect_high

end
end DotJac20261227.CloudSieveDecay170
