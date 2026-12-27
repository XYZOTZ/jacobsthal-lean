import DotJac20261227.CloudSieveDecay170
import DotJac20261227.MorningBetaMesh170
import DotJac20261227.DayInnerBeta1912

open Real Filter Finset
open scoped Topology BigOperators
open JacobsthalQueue.Cell JacobsthalQueue.FinalBridge226
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open LinearSieveFunctions BuchstabBridge NormalizedDeficits
namespace DotJac20261227.DayInnerDefect1912
open DotJac20261227.DayOuter1893 DotJac20261227.DayOuterModel170
open DotJac20261227.DayTrueLocalLoss170 DotJac20261227.CloudSieveDecay170
open DotJac20261227.MorningBetaMesh170 DotJac20261227.DayInnerBeta1912
noncomputable section

theorem extendedEven_le_one {s : ℝ} (hs : 1 < s) : extendedEven s ≤ 1 := by
  by_cases h : s ≤ 2
  · rw [extendedEven,ite_eq_left h]
    have hlog : log (s-1) ≤ 0 := log_nonpos (by linarith) (by linarith)
    exact (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos sieveA_pos.le hlog)
      (by linarith)).trans zero_le_one
  · rw [ordinary_at_even (le_of_not_ge h)]
    have hp := (deficits_pos (show 1 ≤ s by linarith)).1
    unfold lowerDeficit at hp
    linarith

theorem F_nonneg_actual {s : ℝ} (hs : 0 < s) : 0 ≤ F sieveA s := by
  by_cases h : 1 ≤ s
  · have hp := (deficits_pos h).2
    unfold upperDeficit at hp
    linarith
  · rw [F_initial sieveA hs (by linarith)]
    exact div_nonneg sieveA_pos.le hs.le

def actualDefect (Y : ℕ) (sel Q : Finset ℕ) (a : ℕ→ℤ)
    (u v w₀ : ℝ) (R : StateRef) (e : Bool) : ℝ :=
  localDefect Y ((Y:ℝ)*V w₀) E v (beta E v (Nat.primesLE ⌊w₀⌋₊))
    sel (Nat.primesLE ⌊u⌋₊) Q a R e

/-- A uniform bound for the true normalized low-range defect. Only
the required one-sided signs of the two sieve functions are used. -/
theorem actual_small_defect :
    ∃ C u₁ : ℝ, 0 < C ∧ 2 ≤ u₁ ∧
      ∀ (u v w₀ : ℝ) (Y : ℕ) (sel Q : Finset ℕ) (a : ℕ→ℤ)
        (R : StateRef) (e : Bool),
      let J := (Y:ℝ)/(∏ p∈ sel,p:ℕ)
      let βu := beta E v (Nat.primesLE ⌊u⌋₊)
      u₁≤ u → 0< v → w₀≤ u → 0< Y →
      (∀ p∈ sel,p.Prime ∧ u < (p:ℝ)) → (9/10:ℝ)≤ log J/log u →
      (if e then 1< R sel Q e/βu else 0< R sel Q e/βu) →
      actualDefect Y sel Q a u v w₀ R e≤ C := by
  obtain ⟨C,u₁,hC,hu₁,hbase⟩ := normalized_base_upper
  refine ⟨C+1,u₁,by linarith,hu₁,?_⟩
  intro u v w₀ Y sel Q a R e
  dsimp only
  intro hu hv hw₀ hY hs hlen hdom
  let M := (Y:ℝ)*V w₀
  let ρ := V u/V w₀
  have hM : 0 < M := mul_pos (by exact_mod_cast hY) (sourceV_pos w₀)
  have hmass : 0 < mass M sel := mass_pos hM (fun p hp=> (hs p hp).1)
  have hq : 0 ≤ base Y sel (Nat.primesLE ⌊u⌋₊) a/mass M sel := by
    apply div_nonneg _ hmass.le
    unfold base; positivity
  have hρ : 0≤ ρ := div_nonneg (sourceV_pos u).le (sourceV_pos w₀).le
  have hρ1 : ρ≤1 := (div_le_iff₀ (sourceV_pos w₀)).mpr
    (by simpa only [one_mul] using sourceV_antitone hw₀)
  have hbound := hbase u hu Y sel a w₀ hY hs hlen
  change base Y sel (Nat.primesLE ⌊u⌋₊) a/mass M sel≤ C*ρ at hbound
  unfold actualDefect localDefect
  dsimp only
  simp only [reference_identity v u w₀ (R sel Q e) e hv]
  cases e
  · have hdom0 : 0 < R sel Q false/beta E v (Nat.primesLE ⌊u⌋₊) := by simpa using hdom
    have hf : 0≤ kindF false (R sel Q false/beta E v (Nat.primesLE ⌊u⌋₊)) := by
      simpa [kindF] using F_nonneg_actual hdom0
    change max 0 (base Y sel (Nat.primesLE ⌊u⌋₊) a/mass M sel-
      ρ*kindF false (R sel Q false/beta E v (Nat.primesLE ⌊u⌋₊)))≤ C+1
    apply max_le (by linarith)
    nlinarith only [hbound,mul_nonneg hρ hf,mul_le_mul_of_nonneg_left hρ1 hC.le]
  · have hdom1 : 1 < R sel Q true/beta E v (Nat.primesLE ⌊u⌋₊) := by simpa using hdom
    have hf : kindF true (R sel Q true/beta E v (Nat.primesLE ⌊u⌋₊))≤1 := by
      simpa [kindF] using extendedEven_le_one hdom1
    change max 0 (ρ*kindF true (R sel Q true/beta E v (Nat.primesLE ⌊u⌋₊))-
      base Y sel (Nat.primesLE ⌊u⌋₊) a/mass M sel)≤ C+1
    apply max_le (by linarith)
    nlinarith only [hq,hρ1,mul_le_mul_of_nonneg_left hf hρ,hC]

/-- High-R inner local loss on U₀=w^(v^4), actual coordinate length
and *actual* inner β. The ρ factor is simply at most 1, so no new high
cutoff analytic estimate is needed. -/
theorem actual_inner_high_defect :
    ∃ C : ℝ, 0< C ∧ ∀ᶠ w : ℝ in atTop,
      ∀ (Y:ℕ) (sel Q:Finset ℕ) (a:ℕ→ℤ) (w₀:ℝ) (R:StateRef) (e:Bool),
      let v := log w
      let D₀ := v^4
      let u := w^D₀
      let J := (Y:ℝ)/(∏ p∈ sel,p:ℕ)
      0< Y → w₀≤ u → (∀ p∈ sel,p.Prime ∧ u < (p:ℝ)) →
      |R sel Q e-log J/v|≤1 → v^6 < R sel Q e →
      actualDefect Y sel Q a u v w₀ R e≤ C*exp (-v^2/384) := by
  obtain ⟨C,T,hC,hT,H⟩ := local_defect_high
  refine ⟨3+C,by linarith,?_⟩
  filter_upwards [actual_inner_beta_bounds,eventually_ge_atTop (2:ℝ),
    tendsto_log_atTop.eventually_ge_atTop (max 1400 (2*T+2))] with w hb hw hvbig
  intro Y sel Q a w₀ R e
  dsimp only
  intro hY hw₀ hs htrack hR
  let v := log w
  let D₀ := v^4
  let u := w^D₀
  let J := (Y:ℝ)/(∏ p∈ sel,p:ℕ)
  let βu := beta E v (Nat.primesLE ⌊u⌋₊)
  let ρ := V u/V w₀
  change D₀/2≤ βu ∧ βu≤2*D₀ at hb
  have hv1400 : 1400≤ v := (le_max_left _ _).trans hvbig
  have hvT : 2*T+2≤ v := (le_max_right _ _).trans hvbig
  have hv1 : 1≤ v := by linarith
  have hv0 : 0< v := by linarith
  have hw0 : 0< w := by linarith
  have hD₀ : 0< D₀ := by dsimp [D₀]; positivity
  have hβu : 0< βu := by linarith [hb.1]
  have hu : 2≤ u := hw.trans (by
    dsimp only [u]
    conv_lhs => rw [←rpow_one w]
    exact rpow_le_rpow_of_exponent_le (by linarith) (one_le_pow₀ hv1))
  have hlog : log u=D₀*v := by
    dsimp only [u,v]
    rw [log_rpow hw0]
  have hratio : v^2/2≤ log J/log u := by
    rw [hlog]
    have hlogpos : 0< D₀*v := mul_pos hD₀ hv0
    apply (le_div_iff₀ hlogpos).mpr
    have hrad : v^6/2≤ log J/v := by
      change v^6< R sel Q e at hR
      change |R sel Q e-log J/v|≤1 at htrack
      have h6 : 2≤ v^6 := (by norm_num : (2:ℝ)≤1400^6).trans
        (pow_le_pow_left₀ (by norm_num) hv1400 6)
      linarith only [(abs_le.mp htrack).2,hR,h6]
    have h := (le_div_iff₀ hv0).mp hrad
    dsimp only [D₀]
    convert h using 1; ring
  have hreference : v^2/2≤ R sel Q e/βu := by
    apply (le_div_iff₀ hβu).mpr
    calc
      _ ≤ (v^2/2)*(2*D₀) := mul_le_mul_of_nonneg_left hb.2 (by positivity)
      _ = v^6 := by dsimp [D₀]; ring
      _ ≤ _ := hR.le
  have hvBig : (960048:ℝ)≤ v^2/2 := by
    nlinarith only [pow_le_pow_left₀ (show 0≤(1400:ℝ) by norm_num) hv1400 2]
  have hvBigT : T≤ v^2/2 := by
    have h := mul_le_mul_of_nonneg_left hv1 hv0.le
    nlinarith only [h,hvT]
  have hactual := H Y sel Q a u v w₀ R e hu hv0 hY hs
    (hvBig.trans hratio) (hvBigT.trans hreference)
  change actualDefect Y sel Q a u v w₀ R e≤
    ρ*(3*exp (-(log J/log u)/192)+C*exp (-(R sel Q e/βu))) at hactual
  have hρ1 : ρ≤1 := (div_le_iff₀ (sourceV_pos w₀)).mpr
    (by simpa only [one_mul] using sourceV_antitone hw₀)
  have h1 : exp (-(log J/log u)/192)≤ exp (-v^2/384) := exp_le_exp.mpr (by linarith only [hratio])
  have h2 : exp (-(R sel Q e/βu))≤ exp (-v^2/384) := exp_le_exp.mpr (by linarith only [hreference,sq_nonneg v])
  calc
    _ ≤ _ := hactual
    _ ≤ 1*(3*exp (-(log J/log u)/192)+C*exp (-(R sel Q e/βu))) :=
      mul_le_mul_of_nonneg_right hρ1 (by positivity)
    _ ≤ (3+C)*exp (-v^2/384) := by
      nlinarith only [mul_le_mul_of_nonneg_left h1 (show 0≤(3:ℝ) by norm_num),
        mul_le_mul_of_nonneg_left h2 hC.le]

#print axioms extendedEven_le_one
#print axioms F_nonneg_actual
#print axioms actual_small_defect
#print axioms actual_inner_high_defect
end
end DotJac20261227.DayInnerDefect1912
