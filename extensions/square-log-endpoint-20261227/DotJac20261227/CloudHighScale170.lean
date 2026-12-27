import DotJac20261227.CloudSieveDecay170
import DotJac20261227.DayLossScale170

open Finset Real Filter JacobsthalQueue.Cell JacobsthalQueue.FinalBridge226
open DotJac20261227.DayOuter1893 DotJac20261227.DayOuterModel170 DotJac20261227.DayTrueLocalLoss170
open DotJac20261227.CloudBaseSieve170 DotJac20261227.CloudSieveDecay170
open scoped BigOperators Topology

namespace DotJac20261227.CloudHighScale170
noncomputable section

abbrev D := CloudSieveScalar170.D
abbrev U := CloudSieveScalar170.U
abbrev retainedW := CloudSieveScalar170.retainedW

theorem U_tends_atTop (δ:ℝ) (hd:0≤δ) : Tendsto (fun w:ℝ=>U w δ) atTop atTop :=
  CloudSieveScalar170.U_tends_atTop δ hd

theorem log_U (w δ:ℝ) (hw:0<w) :
    Real.log (U w δ)=Real.log w*D w δ :=
  CloudSieveScalar170.log_U w δ hw

theorem retainedW_rate :
    Tendsto (fun w:ℝ=>V (retainedW w)*Real.log w) atTop (𝓝 (1/E)) :=
  CloudSieveScalar170.retainedW_rate

theorem eventual_product_scales (δ:ℝ) (hd:0≤δ) :
    ∀ᶠ w:ℝ in atTop,
    V (U w δ)/V (retainedW w)≤4/D w δ ∧
    beta E (Real.log w) (Nat.primesLE ⌊U w δ⌋₊)≤2*D w δ :=
  CloudSieveScalar170.eventual_product_scales δ hd

theorem actual_high_ratios {w δ lam J R : ℝ} (hd:0≤δ) (hw:1<w)
    (hv:4*(|lam|+1)≤Real.log w)
    (htrack:|R-(Real.log J/Real.log w+lam*Real.log w)|≤1)
    (hR:D w δ*(Real.log w)^2<R)
    (hBeta:beta E (Real.log w) (Nat.primesLE ⌊U w δ⌋₊)≤2*D w δ) :
    (Real.log w)^2/2≤Real.log J/Real.log (U w δ) ∧
    (Real.log w)^2/2≤R/beta E (Real.log w) (Nat.primesLE ⌊U w δ⌋₊) :=
  CloudSieveScalar170.actual_high_ratios hd hw hv htrack hR hBeta
/-- Original (1894), including its actual D=w^δ and true normalization. -/
theorem eventual_actual_upper (δ:ℝ)(hd:0≤δ) :
    ∃ C:ℝ,0<C ∧ ∀ᶠ w:ℝ in atTop,
    ∀ (Y:ℕ) (sel:Finset ℕ) (a:ℕ→ℤ),
    let d := ∏ p∈sel,p
    let J := (Y:ℝ)/(d:ℕ)
    0<Y → (∀ p∈sel,p.Prime ∧ U w δ<(p:ℝ)) →
    (9/10:ℝ)*D w δ≤Real.log J/Real.log w →
    base Y sel (Nat.primesLE ⌊U w δ⌋₊) a/mass ((Y:ℝ)*V (retainedW w)) sel≤C/D w δ := by
  obtain ⟨C,u₀,hC,hu₀,H⟩:=normalized_base_upper
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [(U_tends_atTop δ hd).eventually_ge_atTop u₀,
    eventual_product_scales δ hd,eventually_ge_atTop (2:ℝ)] with w hu hs hw
  intro Y sel a
  dsimp only
  intro hY hp hr
  let d := ∏ p∈sel,p
  let J := (Y:ℝ)/d
  have hD : 0<D w δ := Real.rpow_pos_of_pos (by linarith) _
  have hratio : (9/10:ℝ)≤Real.log J/Real.log (U w δ) := by
    rw [log_U w δ (by linarith),←div_div]
    exact (le_div_iff₀ hD).mpr hr
  have h := H (U w δ) hu Y sel a (retainedW w) hY hp hratio
  exact h.trans (by
    calc
      C*(V (U w δ)/V (retainedW w))≤C*(4/D w δ) := mul_le_mul_of_nonneg_left hs.1 hC.le
      _=4*C/D w δ := by ring)

/-- The actual high-R positive part of (1893): exponentially small in v²,
uniform in Y, residues, selected set and endpoints. Uses source tracking. -/
theorem eventual_actual_high_defect (δ lam:ℝ)(hd:0≤δ) :
    ∃ C:ℝ,0<C ∧ ∀ᶠ w:ℝ in atTop,
    ∀ (Y:ℕ) (sel Q:Finset ℕ) (a:ℕ→ℤ) (R:StateRef) (e:Bool),
    let d : ℕ := ∏ p∈sel,p
    let J := (Y:ℝ)/d
    let v := Real.log w
    0<Y → (∀ p∈sel,p.Prime ∧ U w δ<(p:ℝ)) →
    (|R sel Q e-(Real.log J/v+lam*v)|≤1) →
    D w δ*v^2<R sel Q e →
    localDefect Y ((Y:ℝ)*V (retainedW w)) E v (beta E v (Nat.primesLE ⌊retainedW w⌋₊))
      sel (Nat.primesLE ⌊U w δ⌋₊) Q a R e ≤
      C/D w δ*Real.exp (-(v^2)/384) := by
  obtain ⟨K,T,hK,hT,H⟩ := local_defect_high
  refine ⟨4*(3+K),by positivity,?_⟩
  filter_upwards [(U_tends_atTop δ hd).eventually_ge_atTop (2:ℝ),eventual_product_scales δ hd,
    Real.tendsto_log_atTop.eventually_ge_atTop (max (4*(|lam|+1)) (max 2000 (2*T+1))),
    eventually_ge_atTop (2:ℝ)] with w hu hprod hv hw
  intro Y sel Q a R e
  dsimp only
  intro hY hsel htrack hR
  let v := Real.log w
  let d := ∏ p∈sel,p
  let J := (Y:ℝ)/d
  let βU := beta E v (Nat.primesLE ⌊U w δ⌋₊)
  have hv0 : 0<v := Real.log_pos (by linarith)
  have h₁ : 4*(|lam|+1)≤v := (le_max_left _ _).trans hv
  have h₂ : 2000≤v := (le_max_left _ _).trans ((le_max_right _ _).trans hv)
  have h₃ : 2*T+1≤v := (le_max_right _ _).trans ((le_max_right _ _).trans hv)
  obtain ⟨hr,hb⟩ := actual_high_ratios (δ:=δ) (lam:=lam) (J:=J) hd (by linarith) h₁ htrack hR hprod.2
  have hvSq : (2000:ℝ)^2≤v^2 := pow_le_pow_left₀ (by norm_num) h₂ 2
  have hvge : v≤v^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (show 1≤v by linarith) hv0.le]
  have hlen : 960048≤Real.log J/Real.log (U w δ) := by
    linarith only [hr,hvSq]
  have hB : T≤R sel Q e/βU := by linarith only [hb,h₃,hvge]
  have hh := H Y sel Q a (U w δ) v (retainedW w) R e hu hv0 hY hsel hlen hB
  let eps := Real.exp (-(v^2)/384)
  have heps : 0<eps := Real.exp_pos _
  have hE1 : Real.exp (-(Real.log J/Real.log (U w δ))/192)≤eps :=
    Real.exp_le_exp.mpr (by linarith only [hr])
  have hE2 : Real.exp (-(R sel Q e/βU))≤eps :=
    Real.exp_le_exp.mpr (by linarith only [hb,sq_nonneg v])
  have hρ := (div_pos (V_positive (U w δ)) (V_positive (retainedW w))).le
  apply hh.trans
  calc
    _≤(V (U w δ)/V (retainedW w))*((3+K)*eps) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hE1,mul_le_mul_of_nonneg_left hE2 hK.le]) hρ
    _≤(4/D w δ)*((3+K)*eps) :=
      mul_le_mul_of_nonneg_right hprod.1 (by positivity)
    _= _ := by ring

#print axioms U_tends_atTop
#print axioms log_U
#print axioms retainedW_rate
#print axioms eventual_product_scales
#print axioms actual_high_ratios
#print axioms eventual_actual_upper
#print axioms eventual_actual_high_defect

end
end DotJac20261227.CloudHighScale170
