import CutContinuity
import PointBounds
import FiniteCutIntegral
open Real Set MeasureTheory Filter Topology
namespace JacobsthalQueue.Fixed
open Flow
noncomputable section
def dens (Q : Pair) (ref : Bool→ℝ→ℝ) (i : Bool) (b r : ℝ) :=
    if i then cutO Q (ref true) r b else cutE Q (ref false) r b
def rateD (Q : Pair) (ref : Bool→ℝ→ℝ) (i : Bool) (b r : ℝ) :=
    if i then derivO Q (ref false) (ref true) r b else derivE Q (ref false) (ref true) r b

theorem rate_meas {Q : Pair} {ref : Bool→ℝ→ℝ} (hf : PairCont Q)
    (hm : ∀ i,Measurable (ref i)) (i : Bool) (b : ℝ) : Measurable (rateD Q ref i b) := by
  have qc (j : Bool) (a : ℝ) : Measurable (fun r : ℝ => Q j (r+a) b) :=
    ((hf j).comp (show Continuous (fun r : ℝ => (r+a,b)) by fun_prop)).measurable
  have q1 (j : Bool) : Measurable (fun r : ℝ => Q j r b) := by simpa using qc j 0
  have q2 (j : Bool) : Measurable (fun r : ℝ => Q j (r-b+1) b) := by
    convert qc j (1-b) using 1; funext r; congr 1; ring
  unfold rateD derivO derivE dWeightE dWeightO dSourceE dSourceO weightE weightO wt massW
  cases i <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · apply Measurable.ite (show MeasurableSet (Ioi (2*b)) from measurableSet_Ioi) _ measurable_const;fun_prop
  · apply Measurable.add
    · apply Measurable.ite (show MeasurableSet (Ioi b) from measurableSet_Ioi) _ measurable_const;fun_prop
    · apply Measurable.ite (show MeasurableSet (Ioi (3*b)) from measurableSet_Ioi) _ measurable_const;fun_prop

theorem strip_majorant {Q : Pair} {ref : Bool→ℝ→ℝ} {D K : ℝ}
    (hD : 1≤D) (hK : 0≤K) (hf : PairCont Q)
    (fix : ∀ i r x, x∈Icc 1 D → Q i r x=step Q i r x)
    (bounded : ∀ i r x, x∈Icc 1 D → |Q i r x|≤K)
    {H : ℝ} (hH : 0<H) (dec : ∀ i s, 1≤s → |ref i s-1| ≤ H*exp (-s)) (i : Bool) :
    ∃ M : ℝ→ℝ, IntegrableOn M (Ioi 0) ∧ ∀ x∈Icc 1 D, ∀ r, 0<r →
        |dens Q ref i x r|≤M r ∧ |rateD Q ref i x r|≤M r := by
  let ν := volume.restrict (Ioi (0:ℝ))
  obtain ⟨p,C,hp,hC,hall⟩ := aligned_envelope hD hK hf fix bounded ref hH dec
  let M (r : ℝ) := (4*C)*(r^2*exp (-p*r))
  have hMi : Integrable M ν := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(2:ℝ)) (p:=1) (by norm_num) (by norm_num) hp
    simpa only [M,ν,rpow_two,rpow_one] using h.const_mul (4*C)
  have hpt (x : ℝ) (hx : x∈Icc 1 D) (r : ℝ) (hr : 0<r) :
      |dens Q ref i x r|≤M r ∧ |rateD Q ref i x r|≤M r := by
    have hs := four_point_bounds hx hr.le (mul_nonneg hC.le (exp_pos _).le) (hall x hx r)
    have hh : 0≤r^2*(C*exp (-p*r)) := by positivity
    cases i <;> simp only [dens,rateD,Bool.false_eq_true,ite_false,ite_true,M] <;>
      constructor <;> nlinarith only [hs.1,hs.2.1,hs.2.2.1,hs.2.2.2,hh]
  exact ⟨M,hMi,hpt⟩

theorem differentiable_half_integral {Q : Pair} {ref : Bool→ℝ→ℝ} {D K : ℝ}
    (hK : 0≤K) (hf : PairCont Q) (hODE : RefODE (ref false) (ref true))
    (fix : ∀ i r x, x∈Icc 1 D → Q i r x=step Q i r x)
    (bounded : ∀ i r x, x∈Icc 1 D → |Q i r x|≤K)
    (hcont : ∀ i,ContinuousOn (ref i) (Ioi 0)) (hm : ∀ i,Measurable (ref i))
    {H : ℝ} (hH : 0<H) (dec : ∀ i s, 1≤s → |ref i s-1| ≤ H*exp (-s))
    {b : ℝ} (hb : b∈Ioo 1 D) (i : Bool) :
    IntegrableOn (rateD Q ref i b) (Ioi 0) ∧
    HasDerivAt (fun x => ∫ r in Ioi 0,dens Q ref i x r)
      (∫ r in Ioi 0,rateD Q ref i b r) b := by
  classical
  let ν := volume.restrict (Ioi (0:ℝ))
  obtain ⟨M,hMi,hpt⟩ := strip_majorant (hb.1.trans hb.2).le hK hf fix bounded hH dec i
  have hcj : ContinuousOn (fun v : ℝ×ℝ => dens Q ref i v.2 v.1) quadrant := by
    have h := cut_joint_cont hf _ _ (hcont false) (hcont true)
    cases i
    · exact h.1
    · exact h.2
  have hmeas (x : ℝ) (hx : 0<x) : AEStronglyMeasurable (dens Q ref i x) ν := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    exact hcj.comp (continuous_id.prodMk continuous_const).continuousOn fun r hr => ⟨hr,hx⟩
  let cuts (r : ℝ) : Finset ℝ := {r/2,r/3,r}
  have hn (v : ℝ) : ∀ᵐ r ∂ν,r≠v := by
    apply ae_restrict_of_ae
    apply ae_iff.mpr
    have he : {a : ℝ | ¬ a≠v} = ({v} : Set ℝ) := by ext a; simp
    rw [he];exact measure_singleton v
  apply finite_cut_integral_deriv (μ:=ν) (dens Q ref i) (rateD Q ref i) cuts M hb
  · filter_upwards [Ioi_mem_nhds (zero_lt_one.trans hb.1)] with x hx; exact hmeas x hx
  · apply hMi.mono' (hmeas b (zero_lt_one.trans hb.1))
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
    exact (hpt b ⟨hb.1.le,hb.2.le⟩ r hr).1
  · exact (rate_meas hf hm i b).aestronglyMeasurable
  · exact hMi
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
    exact hcj.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx =>
      ⟨hr,zero_lt_one.trans_le hx.1⟩
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
    intro x hx hcut
    have h1 : x≠r := fun he => hcut (by simp [cuts,he])
    have h2 : 2*x≠r := fun he => hcut (by simp [cuts,show x=r/2 by linarith])
    have h3 : 3*x≠r := fun he => hcut (by simp [cuts,show x=r/3 by linarith])
    refine ⟨?_,(hpt x ⟨hx.1.le,hx.2.le⟩ r hr).2⟩
    cases i
    · exact deriv_cutE _ _ hODE hf fix hx h2
    · exact deriv_cutO _ _ hODE hf fix hx h1 h3
  · filter_upwards [hn b,hn (2*b),hn (3*b)] with r h1 h2 h3
    simp [cuts,show b≠r/2 by intro he;apply h2;linarith,show b≠r/3 by intro he;apply h3;linarith,h1.symm]
end
end JacobsthalQueue.Fixed