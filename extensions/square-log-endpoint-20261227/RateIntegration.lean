import MovingArea
open Real Set MeasureTheory Filter Topology
namespace JacobsthalQueue.Fixed
open Flow
noncomputable section

private theorem split_known {μ : Measure ℝ} (f g : ℝ→ℝ) (hf : Integrable f μ)
    (hh : Integrable (fun r => f r+g r) μ) :
    (∫ r,f r+g r ∂μ)=(∫ r,f r ∂μ)+∫ r,g r ∂μ := by
  have hg := hh.sub hf
  have hgi : Integrable g μ := hg.congr (Eventually.of_forall fun _ => add_sub_cancel_left ..)
  exact integral_add hf hgi

theorem two_rates_eq {Q : Pair} {ref : Bool→ℝ→ℝ} {b : ℝ} (hb : 0≤b)
    (hi : ∀ i,IntegrableOn (rateD Q ref i b) (Ioi 0))
    (he : IntegrableOn (dWeightE Q (fun r => ref false (r/b)/b) b) (Ioi (2*b)))
    (ho : IntegrableOn (dWeightO Q (fun r => ref true (r/b)/b) b) (Ioi b)) :
    (∫ r in Ioi 0,rateD Q ref false b r)+(∫ r in Ioi 0,rateD Q ref true b r)=
    fourAreas Q (fun r => ref false (r/b)/b) (fun r => ref true (r/b)/b) b := by
  let l := fun r => ref false (r/b)/b
  let u := fun r => ref true (r/b)/b
  let ν := volume.restrict (Ioi (0:ℝ))
  have ic {k : ℝ} (g : ℝ→ℝ) (hg : IntegrableOn g (Ioi k)) :
      Integrable (fun r => if k<r then g r else 0) ν := by
    exact ((integrable_indicator_iff measurableSet_Ioi).mpr hg).integrableOn
  have e (r : ℝ) : rateD Q ref false b r =
      (if 2*b<r then dWeightE Q l b r else 0)+(if 2*b<r then dSourceE Q u b r else 0) := by
    by_cases h : 2*b<r <;> simp [rateD,derivE,l,u,h]
  have o (r : ℝ) : rateD Q ref true b r =
      (if b<r then dWeightO Q u b r else 0)+(if 3*b<r then dSourceO Q l b r else 0) := rfl
  have h₁ := hi false
  have h₂ := hi true
  simp only [funext e] at h₁ ⊢
  simp only [funext o] at h₂ ⊢
  rw [split_known _ _ (ic _ he) h₁,split_known _ _ (ic _ ho) h₂,
    restrict_cut (show 0≤2*b by linarith),restrict_cut (show 0≤2*b by linarith),
    restrict_cut hb,restrict_cut (show 0≤3*b by linarith)]
  unfold fourAreas; ring

theorem weight_terms {Q : Pair} {ref : Bool→ℝ→ℝ} {D K b : ℝ} (hb : b∈Icc 1 D)
    (hK : 0≤K) (hf : PairCont Q)
    (fix : ∀ i r x, x∈Icc 1 D → Q i r x=step Q i r x)
    (bounded : ∀ i r x, x∈Icc 1 D → |Q i r x|≤K)
    (hcont : ∀ i, ContinuousOn (ref i) (Ioi 0))
    {H : ℝ} (hH : 0<H) (dec : ∀ i s, 1≤s → |ref i s-1|≤H*exp (-s)) :
    IntegrableOn (dWeightE Q (fun r => ref false (r/b)/b) b) (Ioi (2*b)) ∧
    IntegrableOn (dWeightO Q (fun r => ref true (r/b)/b) b) (Ioi b) := by
  have hb0 := zero_lt_one.trans_le hb.1
  have rC {a : ℝ} (ha : b≤a) (i : Bool) :
      ContinuousOn (fun x => ref i (x/b)/b) (Ioi a) :=
    ((hcont i).comp (continuous_id.div_const b).continuousOn fun x hx => div_pos (hb0.trans (ha.trans_lt hx)) hb0).div_const _
  have qC (i : Bool) : Continuous (fun r : ℝ => Q i r b) :=
    (hf i).comp (continuous_id.prodMk continuous_const)
  have qr (a : ℝ) (i : Bool) : ExpResidual a (1/b) (fun r => Q i r b) := by
    simpa using (flow_residual (a:=a) hb hK (show 0≤(0:ℝ) by norm_num) hf fix bounded i)
  have h2 : b≤2*b := by linarith
  constructor
  · apply weighted_residual_integrable (show 0≤2*b by linarith)
      (show ContinuousOn (fun x => -massW b x) _ by unfold massW;fun_prop)
      (qC false).continuousOn (rC h2 false) zero_le_one
    · intro x _; simp only [abs_neg,massW,abs_of_nonneg (div_nonneg (sq_nonneg x) (sq_nonneg b)),one_mul]
      exact div_le_self (sq_nonneg x) (one_le_pow₀ hb.1)
    · exact qr _ _
    · exact ref_residual hb.1 h2 hH (dec false)
  · apply weighted_residual_integrable hb0.le
      (show ContinuousOn (fun x => -wt b x) _ by unfold wt;fun_prop)
      (rC le_rfl true) (qC true).continuousOn zero_le_one
    · intro x hx
      simp only [abs_neg,wt,one_mul]; apply abs_le.mpr
      have hh := div_le_self (sq_nonneg x) (one_le_pow₀ hb.1 (n:=2))
      constructor <;> linarith [one_le_pow₀ (hb.1.trans hx.le) (n:=2), div_nonneg (sq_nonneg x) (sq_nonneg b)]
    · exact ref_residual hb.1 le_rfl hH (dec true)
    · exact qr _ _
end
end JacobsthalQueue.Fixed