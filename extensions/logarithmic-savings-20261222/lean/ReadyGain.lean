import RateIntegration
import FullCancellation
import ActualGain
open Real Set MeasureTheory Filter Topology
namespace JacobsthalQueue.Fixed
open Flow
noncomputable section

theorem moving_area_hasDerivAt {Q : Pair} {ref : Bool→ℝ→ℝ} {D K b : ℝ}
    (hb : b∈Ioo 1 D) (hK : 0≤K) (hf : PairCont Q) (hODE : RefODE (ref false) (ref true))
    (fixed : ∀ i r x, x∈Icc 1 D → Q i r x=step Q i r x)
    (bounded : ∀ i r x, x∈Icc 1 D → |Q i r x|≤K)
    (hcont : ∀ i,ContinuousOn (ref i) (Ioi 0)) (hm : ∀ i,Measurable (ref i))
    {H : ℝ} (hH : 0<H) (dec : ∀ i s, 1≤s → |ref i s-1| ≤ H*exp (-s)) :
    HasDerivAt (Area Q (ref false) (ref true)) (OddArea Q b+EvenArea Q b) b := by
  have hb0 := zero_lt_one.trans hb.1
  have hh : b∈Icc 1 D := ⟨hb.1.le,hb.2.le⟩
  have v := differentiable_half_integral hK hf hODE fixed bounded hcont hm hH dec hb
  have w := weight_terms hh hK hf fixed bounded hcont hH dec
  have c (i : Bool) : ContinuousOn (ref i) (Ici 1) := (hcont i).mono fun x hx => show 0<x from lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (show 1≤x from hx)
  have cancel := cancel_four_of_decay hh hK hf fixed bounded _ _ (c false) (c true) hH (dec false) (dec true)
  have sum := (v false).2.fun_add (v true).2
  rw [two_rates_eq hb0.le (fun i => (v i).1) w.1 w.2,cancel] at sum
  apply sum.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hb0] with y hy
  exact area_two_halves Q ref hy.le

theorem increase_on_interval {a b : ℝ} {f g : ℝ→ℝ} (hab : a≤b) (hc : ContinuousOn f (Icc a b))
    (hder : ∀ x∈Ioo a b, HasDerivAt f (g x) x ∧ 0≤g x) : f a ≤ f b := by
  rcases eq_or_lt_of_le hab with rfl|hlt
  · exact le_rfl
  have hdiff : DifferentiableOn ℝ f (Ioo a b) := fun x hx =>
    (hder x hx).1.differentiableAt.differentiableWithinAt
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope f hlt hc hdiff
  rw [(hder x hx).1.deriv] at he
  have heq := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp he
  have h := mul_nonneg (hder x hx).2 (sub_nonneg.mpr hab)
  linarith

theorem primFloor_deriv {x : ℝ} (hx : 0<x) : HasDerivAt primFloor (dFloor x) x := by
  have h := ((hasDerivAt_log hx.ne').const_mul 4).add
      ((hasDerivAt_const x (2+3*log 3)).fun_div (hasDerivAt_id x) hx.ne')
  convert h using 1 <;> simp only [dFloor,id_eq] <;> try rfl
  field_simp;ring

theorem continuous_gain_comparison {Q : Pair} {A : ℝ→ℝ} {D K b : ℝ} (hb : 2≤b) (hstrip : b≤D)
    (hK : 0≤K) (hf : PairCont Q)
    (fixed : ∀ i r x, x∈Icc 1 D → Q i r x=step Q i r x)
    (bounded : ∀ i r x, x∈Icc 1 D → |Q i r x|≤K)
    (hinit : A 1=8/3) (hcont : ContinuousOn A (Icc 1 D))
    (hder : ∀ x∈Ioo 1 D, HasDerivAt A (OddArea Q x+EvenArea Q x) x) :
    8/3+4*log (b/2)-(2+3*log 3)*(1/2-1/b) ≤ A b ∧ 4*log (b/2)<A b := by
  have h12 : (1:ℝ)≤2 := by norm_num
  have h2D := hb.trans hstrip
  have h2 : A 1 ≤ A 2 := by
    apply increase_on_interval h12 (hcont.mono (Icc_subset_Icc_right h2D))
    intro x hx
    exact ⟨hder x ⟨hx.1,hx.2.trans_le h2D⟩,kernels_nonneg ⟨hx.1.le,hx.2.le.trans h2D⟩ hK hf fixed bounded⟩
  have hsub : Icc 2 b ⊆ Icc 1 D := Icc_subset_Icc h12 hstrip
  have hc : ContinuousOn (fun x => A x-primFloor x) (Icc 2 b) :=
    (hcont.mono hsub).sub fun x hx => (primFloor_deriv (zero_lt_two.trans_le hx.1)).continuousAt.continuousWithinAt
  have hmon : A 2-primFloor 2 ≤ A b-primFloor b := by
    apply increase_on_interval (f:=fun x => A x-primFloor x) hb hc
    intro x hx
    have hv := hder x ⟨h12.trans_lt hx.1,hx.2.trans_le hstrip⟩
    exact ⟨hv.fun_sub (primFloor_deriv (zero_lt_two.trans hx.1)),
      sub_nonneg.mpr (area_lower_of_flow hx.1.le (hx.2.le.trans hstrip) hK hf fixed bounded)⟩
  have hp : primFloor b-primFloor 2 = 4*log (b/2)-(2+3*log 3)*(1/2-1/b) := by
    unfold primFloor
    rw [log_div (by linarith : b≠0) (by norm_num)]
    ring
  have hmain : 8/3+4*log (b/2)-(2+3*log 3)*(1/2-1/b) ≤ A b := by linarith
  exact ⟨hmain,(gain_strict hb).trans_le hmain⟩
end
end JacobsthalQueue.Fixed
