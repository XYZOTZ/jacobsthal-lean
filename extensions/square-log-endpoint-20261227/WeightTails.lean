import AbsoluteGain
import UniformTail
open Real Set MeasureTheory Filter
namespace JacobsthalQueue.Fixed
open Flow
noncomputable section

/-- Exponential convergence to a reference constant on the indicated
half-line, with no integrability hypothesis. -/
def ExpResidual (a z : ℝ) (f : ℝ→ℝ) : Prop :=
 ∃ p C : ℝ, 0<p ∧ 0<C ∧ ∀ x∈Ioi a, |f x-z| ≤ C*exp (-p*x)

theorem flow_residual {Q : Pair} {D K b a w : ℝ} (hb : b∈Icc 1 D)
    (hK : 0≤K) (hw : 0≤w) (hf : PairCont Q)
    (fixed : ∀ i r x, x∈Icc 1 D → Q i r x=step Q i r x)
    (bounded : ∀ i r x, x∈Icc 1 D → |Q i r x|≤K) (i : Bool) :
    ExpResidual a (1/b) (fun r => Q i (r+w) b) := by
  obtain ⟨p,C,hp,hC,hs⟩ := uniform_exp_envelope (hb.1.trans hb.2) hK hf fixed bounded
  exact ⟨p,C,hp,hC,fun x _ => (hs b hb i (x+w)).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [mul_nonneg hp.le hw])) hC.le)⟩

theorem clipped_residual {a z : ℝ} {u : ℝ→ℝ} (hz : 0≤z) (h : ExpResidual a z u) :
    ExpResidual a z (fun x => max (u x) 0) := by
  obtain ⟨p,C,hp,hC,hu⟩ := h
  refine ⟨p,C,hp,hC,fun x hx => le_trans ?_ (hu x hx)⟩
  simpa [max_eq_left hz] using (abs_max_sub_max_le_abs (u x) z 0)

theorem ref_residual {b a H : ℝ} {u : ℝ→ℝ} (hb : 1≤b) (ha : b≤a) (hH : 0<H)
    (hold : ∀ x, 1≤x → |u x-1| ≤ H*exp (-x)) :
    ExpResidual a (1/b) (fun r => u (r/b)/b) := by
  have hb0 : 0<b := zero_lt_one.trans_le hb
  refine ⟨1/b,H/b,by positivity,by positivity,?_⟩
  intro x hx
  have hs : 1≤x/b := (le_div_iff₀ hb0).mpr (by simpa using ha.trans hx.le)
  rw [←sub_div,abs_div,abs_of_pos hb0]
  have hh := div_le_div_of_nonneg_right (hold (x/b) hs) hb0.le
  convert hh using 1 <;> ring_nf

/-- Products that are polynomially bounded times differences of like
profiles are genuinely integrable on the half-line. No cancellation
across divergent integrals is used. -/
theorem weighted_residual_integrable {a z : ℝ} (ha : 0≤a)
    {w u v : ℝ→ℝ} (hw : ContinuousOn w (Ioi a)) (hu : ContinuousOn u (Ioi a))
    (hv : ContinuousOn v (Ioi a)) {H : ℝ} (hH : 0≤H)
    (hpw : ∀ x∈Ioi a, |w x| ≤ H*x^2)
    (hue : ExpResidual a z u) (hve : ExpResidual a z v) :
    IntegrableOn (fun x => w x * (u x-v x)) (Ioi a) := by
  obtain ⟨p,C,hp,hC,up⟩ := hue
  obtain ⟨q,B,hq,hB,vq⟩ := hve
  let t := min p q
  have ht : 0<t := lt_min hp hq
  have hGauss : IntegrableOn (fun x:ℝ => x^2*exp (-t*x)) (Ioi a) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(2:ℝ)) (p:=1) (by norm_num) (by norm_num) ht
    simpa only [rpow_two,rpow_one] using h.mono_set (Ioi_subset_Ioi ha)
  apply (hGauss.const_mul (H*(C+B))).mono'
    ((hw.mul (hu.sub hv)).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  have hx0 := ha.trans hx.le
  have h₁ := (up x hx).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_left p q)) hx0] : -p*x≤-t*x)) hC.le)
  have h₂ := (vq x hx).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_right p q)) hx0] : -q*x≤-t*x)) hB.le)
  have hΔ : |u x-v x| ≤ (C+B)*exp (-t*x) := by
    have h := abs_sub_le (u x) z (v x)
    rw [abs_sub_comm z (v x)] at h
    nlinarith only [h,h₁,h₂]
  change ‖w x*(u x-v x)‖ ≤ _
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul (hpw x hx) hΔ (abs_nonneg _) (mul_nonneg hH (sq_nonneg _))).trans_eq (by ring)
end
end JacobsthalQueue.Fixed