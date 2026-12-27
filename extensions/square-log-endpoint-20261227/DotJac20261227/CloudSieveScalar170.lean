import DotJac20261227.DayLossScale170
import OAI.NumberTheory.Jacobsthal.Analysis.WeightFutureIntegrals

open Finset Real Filter JacobsthalQueue.FinalBridge226
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open LinearSieveFunctions BuchstabBridge NormalizedDeficits
open scoped BigOperators Topology

namespace DotJac20261227.CloudSieveScalar170
noncomputable section

theorem scalar_V_positive (u:ℝ) : 0<V u := by
  unfold V
  apply Finset.prod_pos
  intro p hp
  have hprime := (Nat.mem_primesLE.mp hp).2
  have hp1 : (1:ℝ)<p := by exact_mod_cast hprime.one_lt
  exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ)<p)).mpr hp1)

theorem ordinary_exp_decay :
    ∃ C T:ℝ,0<C ∧ 3≤T ∧ ∀ s : ℝ, T ≤ s →
      (|F sieveA s-1|≤C*Real.exp (-s)) ∧ (|f sieveA s-1|≤C*Real.exp (-s)) := by
  obtain ⟨C,hC,T,hT,hρ⟩ := DickmanDecay.rho_exponential_majorant 1
  refine ⟨sieveA*C*Real.exp 1,T+1,mul_pos (mul_pos sieveA_pos hC) (Real.exp_pos _),by linarith,?_⟩
  intro s hs
  have hs1 : (1 : ℝ) ≤ s := by linarith
  have hd := deficits_pos hs1
  have hg := deficit_sum s
  have hbound : gap s ≤ sieveA*C*Real.exp 1*Real.exp (-s) := by
    rw [gap_eq_rho hs1]
    calc
      _ ≤ sieveA*Dickman.rho (s-1) := div_le_self
        (mul_nonneg sieveA_pos.le (Dickman.rho_nonneg _)) hs1
      _ ≤ sieveA*(C*Real.exp (-(1:ℝ)*(s-1))) :=
        mul_le_mul_of_nonneg_left (hρ _ (by linarith)) sieveA_pos.le
      _ = _ := by
        rw [show -(1:ℝ)*(s-1)=1+(-s) by ring,Real.exp_add]
        ring
  constructor
  · rw [abs_of_nonneg (show 0≤F sieveA s-1 from hd.2.le)]
    exact (show upperDeficit s≤gap s by linarith [hd.1]).trans hbound
  · have hneg : f sieveA s-1≤0 := by
      have hh := hd.1
      unfold lowerDeficit at hh
      linarith
    rw [abs_of_nonpos hneg]
    have he : -(f sieveA s-1)=lowerDeficit s := by unfold lowerDeficit;ring
    rw [he]
    exact (show lowerDeficit s≤gap s by linarith [hd.2]).trans hbound

def D (w δ : ℝ) := w^δ
def U (w δ : ℝ) := w^(D w δ)
def retainedW (w:ℝ) := w/(Real.log w)^12

theorem U_tends_atTop (δ:ℝ) (hd:0≤δ) : Tendsto (fun w:ℝ=>U w δ) atTop atTop := by
  apply tendsto_atTop.mpr
  intro x
  filter_upwards [eventually_ge_atTop (max 1 x)] with w hw
  have hw1 : 1≤w := (le_max_left _ _).trans hw
  calc
    x≤w := (le_max_right _ _).trans hw
    _=w^(1:ℝ) := (Real.rpow_one w).symm
    _≤U w δ := Real.rpow_le_rpow_of_exponent_le hw1 (Real.one_le_rpow hw1 hd)

theorem log_U (w δ:ℝ) (hw:0<w) :
    Real.log (U w δ)=Real.log w*D w δ := by
  unfold U
  rw [Real.log_rpow hw,mul_comm]

theorem retainedW_rate :
    Tendsto (fun w:ℝ=>V (retainedW w)*Real.log w) atTop (𝓝 (1/E)) := by
  have h := DotJac20261227.DayLossScale170.retained_product_rate.comp Real.tendsto_exp_atTop
  apply h.congr
  intro w
  simp only [Function.comp_apply,DotJac20261227.DayLossScale170.retained,Real.log_exp,retainedW]

/-- Product bounds at *actual* U=w^(w^δ) and w₀=w/v^12,
hence ρ(U)≤4/D and β(U)≤2D. Both endpoints are true prime products. -/
theorem eventual_product_scales (δ:ℝ) (hd:0≤δ) :
    ∀ᶠ w:ℝ in atTop,
    V (U w δ)/V (retainedW w)≤4/D w δ ∧
    1/(E*Real.log w*V (U w δ))≤2*D w δ := by
  have hU := DotJac20261227.DayRoot170.product_main.comp (U_tends_atTop δ hd)
  have hw0 := retainedW_rate
  have hE := E_pos
  have hlow : 1/(2*E)<1/E := by
    have h : 0<E:=hE
    exact one_div_lt_one_div_of_lt h (by linarith)
  have hup : 1/E<2/E := (div_lt_div_iff_of_pos_right hE).mpr (by norm_num)
  filter_upwards [hU.eventually (Ioo_mem_nhds hlow hup),hw0.eventually (Ioi_mem_nhds hlow),
    eventually_ge_atTop (2:ℝ)] with w hu hret hw
  have hwpos : 0<w := by linarith
  have hv : 0<Real.log w := Real.log_pos (by linarith)
  have hD : 0<D w δ := Real.rpow_pos_of_pos hwpos _
  have hP := scalar_V_positive (U w δ)
  have hW := scalar_V_positive (retainedW w)
  change 1/(2*E)<V (U w δ)*Real.log (U w δ) ∧
    V (U w δ)*Real.log (U w δ)<2/E at hu
  change 1/(2*E)<V (retainedW w)*Real.log w at hret
  rw [log_U w δ hwpos] at hu
  constructor
  · apply (div_le_div_iff₀ hW hD).mpr
    have hU1 := (lt_div_iff₀ hE).mp hu.2
    have hW1 := (div_lt_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hE)).mp hret
    -- cancel the common positive E and v.
    by_contra! hh
    have hh' := mul_lt_mul_of_pos_left hh (mul_pos hE hv)
    nlinarith only [hU1,hW1,hh']
  · apply (div_le_iff₀ (mul_pos (mul_pos hE hv) hP)).mpr
    have hU0 := (div_lt_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hE)).mp hu.1
    nlinarith only [hU0]

/-- Derive both actual high ratios from the manuscript tracking (1891).
The displayed bounded tracking follows from the source path global drift,
not from any hypothesis about the discrete sieve. -/
theorem actual_high_ratios {w δ lam J R : ℝ} (hd:0≤δ) (hw:1<w)
    (hv:4*(|lam|+1)≤Real.log w)
    (htrack:|R-(Real.log J/Real.log w+lam*Real.log w)|≤1)
    (hR:D w δ*(Real.log w)^2<R)
    (hBeta:1/(E*Real.log w*V (U w δ))≤2*D w δ) :
    (Real.log w)^2/2≤Real.log J/Real.log (U w δ) ∧
    (Real.log w)^2/2≤R/(1/(E*Real.log w*V (U w δ))) := by
  let v:=Real.log w
  let d:=D w δ
  let b:=1/(E*v*V (U w δ))
  have hv0 : 0<v := Real.log_pos hw
  have hv1 : 1≤v := by linarith [abs_nonneg lam]
  have hd1 : 1≤d := Real.one_le_rpow hw.le hd
  have hd0 : 0<d := by linarith
  have hl : lam*v+1≤v^2/2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (le_abs_self lam) hv0.le,
      mul_le_mul_of_nonneg_right hv hv0.le,hv1]
  have hl2 : v^2/2≤d*v^2/2 :=
    div_le_div_of_nonneg_right (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hd1 (sq_nonneg v)) (by norm_num)
  have hsum : d*(v^2/2)+(lam*v+1)≤d*v^2 := by nlinarith only [hl,hl2]
  have hr : d*(v^2/2)≤Real.log J/v := by linarith only [hR,(abs_le.mp htrack).2,hsum]
  have hb : 0<b := by
    change 0<1/(E*v*V (U w δ))
    exact div_pos zero_lt_one (mul_pos (mul_pos E_pos hv0) (scalar_V_positive _))
  constructor
  · rw [log_U w δ (by linarith),←div_div]
    exact (le_div_iff₀ hd0).mpr (by simpa [mul_comm] using hr)
  · apply (le_div_iff₀ hb).mpr
    calc
      _≤v^2/2*(2*d) := mul_le_mul_of_nonneg_left hBeta (by positivity)
      _≤R := by nlinarith only [hR]


/-- The actual cutoff is eventually below z=e^w when δ<1. -/
theorem cutoff_lt_root (δ:ℝ) (hd:δ<1) :
    ∀ᶠ w:ℝ in atTop, U w δ<Real.exp w := by
  have he : 0<1-δ := by linarith
  have hsmall := (isLittleO_log_rpow_rpow_atTop (1:ℝ) he).tendsto_div_nhds_zero
  simp only [Real.rpow_one] at hsmall
  filter_upwards [hsmall.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num)),
    eventually_ge_atTop (2:ℝ)] with w hr hw
  have hw0 : 0<w := by linarith
  have h := (div_lt_iff₀ (Real.rpow_pos_of_pos hw0 _)).mp hr
  apply (Real.log_lt_log_iff (show 0<U w δ from Real.rpow_pos_of_pos hw0 _) (Real.exp_pos _)).mp
  rw [log_U w δ hw0,Real.log_exp]
  unfold D
  calc
    _<w^(1-δ)*w^δ := mul_lt_mul_of_pos_right (by simpa using h) (Real.rpow_pos_of_pos hw0 _)
    _=w := by rw [←Real.rpow_add hw0,sub_add_cancel,Real.rpow_one]

/-- A uniform bound sufficient to suppress the whole high-R tree
normalized at the actual B² scale. This turns pointwise exponential
defect and (1895) into a real o(B^-2) bound. -/
theorem high_weight_loss_negligible (δ C:ℝ) (hd:0≤δ) (hC:0≤C) :
    Tendsto (fun w:ℝ => (w/Real.log w)^2 *
      (4*(w/Real.log w)/D w δ)*(C/D w δ*Real.exp (-(Real.log w)^2/384))) atTop (𝓝 0) := by
  have h : Tendsto (fun w : ℝ=>4*C/w) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero: Tendsto Inv.inv atTop (𝓝 (0:ℝ))).const_mul (4*C)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with w hw
    have hw0 : 0<w := by linarith
    have hv : 0<Real.log w := Real.log_pos (by linarith)
    have hd0 : 0<D w δ := Real.rpow_pos_of_pos hw0 _
    positivity
  · filter_upwards [eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (1536:ℝ)] with w hw hv
    let v := Real.log w
    let B := w/v
    let d := D w δ
    have hw0 : 0<w := by linarith
    have hv0 : 0<v := by linarith
    have hv1 : 1≤v := by linarith
    have hd1 : 1≤d := Real.one_le_rpow (by linarith : 1≤w) hd
    have hd0 : 0<d := by linarith
    have hB : 0<B := div_pos hw0 hv0
    have hBw : B≤w := div_le_self hw0.le hv1
    have hexp : Real.exp (-(v^2)/384)≤1/w^4 := by
      calc
        _≤Real.exp (-(4*v)) := Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hv hv0.le])
        _=1/w^4 := by
          rw [Real.exp_neg,show 4*v=(4:ℕ)*v by norm_num,Real.exp_nat_mul]
          dsimp [v]
          rw [Real.exp_log hw0,one_div]
    have h1 : 4*B/d≤4*w := (div_le_self (by positivity) hd1).trans
      (mul_le_mul_of_nonneg_left hBw (by norm_num))
    have h2 : C/d*Real.exp (-(v^2)/384)≤C*(1/w^4) :=
      mul_le_mul (div_le_self hC hd1) hexp (Real.exp_pos _).le hC
    change B^2*(4*B/d)*(C/d*Real.exp (-(v^2)/384))≤4*C/w
    calc
      _≤w^2*(4*w)*(C*(1/w^4)) := by
        apply mul_le_mul
        · exact mul_le_mul (pow_le_pow_left₀ hB.le hBw 2) h1 (by positivity) (by positivity)
        · exact h2
        · positivity
        · positivity
      _=4*C/w := by field_simp [hw0.ne']


#print axioms scalar_V_positive
#print axioms ordinary_exp_decay
#print axioms U_tends_atTop
#print axioms log_U
#print axioms retainedW_rate
#print axioms eventual_product_scales
#print axioms actual_high_ratios
#print axioms cutoff_lt_root
#print axioms high_weight_loss_negligible
end
end DotJac20261227.CloudSieveScalar170
