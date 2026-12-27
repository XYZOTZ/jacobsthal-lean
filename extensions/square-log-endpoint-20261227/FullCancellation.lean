import WeightTails
import AreaCancellation
open Real Set MeasureTheory Filter
namespace JacobsthalQueue.Fixed
open Flow
noncomputable section

/-- The four separate terms of the Leibniz derivative can all be integrated,
including the individually translated source terms. -/
theorem cancel_four_of_decay {Q : Pair} {D K b : ℝ} (hb : b∈Icc 1 D)
    (hK : 0≤K) (hf : PairCont Q)
    (fixed : ∀ i r x, x∈Icc 1 D → Q i r x=step Q i r x)
    (bounded : ∀ i r x, x∈Icc 1 D → |Q i r x|≤K)
    (L U : ℝ→ℝ) (hlc : ContinuousOn L (Ici 1)) (huc : ContinuousOn U (Ici 1))
    {H : ℝ} (hH : 0<H) (hL : ∀ s, 1≤s → |L s-1|≤H*exp (-s))
    (hU : ∀ s, 1≤s → |U s-1|≤H*exp (-s)) :
    fourAreas Q (fun x => L (x/b)/b) (fun x => U (x/b)/b) b=OddArea Q b+EvenArea Q b := by
  have hb0 : 0<b := zero_lt_one.trans_le hb.1
  have wt0 : ∀ x, b≤x → |wt b x| ≤ 1*x^2 := by
    intro x hx
    unfold wt; apply abs_le.mpr
    have hq := div_nonneg (sq_nonneg x) (sq_nonneg b)
    have he : x^2/b^2≤x^2 := (div_le_iff₀ (sq_pos_of_pos hb0)).mpr
      (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hb.1))
    constructor <;> linarith [one_le_pow₀ (hb.1.trans hx) (n:=2)]
  have mass0 : ∀ x : ℝ, |massW b x| ≤ 1*x^2 := by
    intro x; unfold massW
    rw [abs_of_nonneg (div_nonneg (sq_nonneg x) (sq_nonneg b)),one_mul,
      div_le_iff₀ (sq_pos_of_pos hb0)]
    exact le_mul_of_one_le_right (sq_nonneg x) (one_le_pow₀ hb.1)
  have rC {a : ℝ} (ha : b≤a) (g : ℝ→ℝ) (hg : ContinuousOn g (Ici 1)) :
      ContinuousOn (fun x => g (x/b)/b) (Ioi a) := by
    apply ContinuousOn.div_const
    exact hg.comp (continuous_id.div_const b).continuousOn fun _ hx =>
      (le_div_iff₀ hb0).mpr (by simpa using ha.trans hx.le)
  have qC (i : Bool) (w : ℝ) : Continuous (fun x : ℝ => Q i (x+w) b) :=
    (hf i).comp (show Continuous (fun x : ℝ => (x+w,b)) by fun_prop)
  have qr (a : ℝ) (i : Bool) : ExpResidual a (1/b) (fun x => Q i x b) := by
    simpa using (flow_residual (a:=a) hb hK (show 0≤(0:ℝ) by norm_num) hf fixed bounded i)
  have qct (i : Bool) : Continuous (fun x : ℝ => Q i x b) := by simpa using qC i 0
  have h2 : b≤2*b := by linarith
  let l (x : ℝ) := L (x/b)/b
  let u (x : ℝ) := U (x/b)/b
  apply cancel_four hb0
  · apply weighted_residual_integrable (show 0≤2*b by linarith)
      (show ContinuousOn (fun x => -massW b x) _ by unfold massW; fun_prop)
      (qct false).continuousOn (rC h2 L hlc) zero_le_one
    · intro x _; simpa using mass0 x
    · exact qr _ _
    · exact ref_residual hb.1 h2 hH hL
  · apply weighted_residual_integrable hb0.le
      (show ContinuousOn (fun x => -(wt b x)) _ by unfold wt; fun_prop)
      (rC le_rfl U huc) (qct true).continuousOn zero_le_one
    · intro x hx; simpa using wt0 x hx.le
    · exact ref_residual hb.1 le_rfl hH hU
    · exact qr _ _
  · have wEq (x : ℝ) : weightE (x+b) b/b=wt b x := by unfold weightE wt; field_simp [hb0.ne'];ring
    simp only [dSourceE,wEq,add_sub_cancel_right]
    apply weighted_residual_integrable hb0.le
      (show ContinuousOn (wt b) _ by unfold wt; fun_prop)
      (rC le_rfl U huc) (qC true 1).continuousOn zero_le_one
    · intro x hx; exact wt0 x hx.le
    · exact ref_residual hb.1 le_rfl hH hU
    · exact flow_residual hb hK zero_le_one hf fixed bounded _
  · have wEq (x : ℝ) : weightO (x+b) b/b=massW b x := by unfold weightO massW; field_simp [hb0.ne'];ring
    simp only [dSourceO,wEq,add_sub_cancel_right]
    apply weighted_residual_integrable (show 0≤2*b by linarith)
      (show ContinuousOn (massW b) _ by unfold massW; fun_prop)
      ((qC false 1).max continuous_const).continuousOn (rC h2 L hlc) zero_le_one
    · intro x _; exact mass0 x
    · exact clipped_residual (by positivity) (flow_residual hb hK zero_le_one hf fixed bounded _)
    · exact ref_residual hb.1 h2 hH hL
end
end JacobsthalQueue.Fixed