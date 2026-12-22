import ImproperLeibniz
open Real Set MeasureTheory Filter Topology
namespace JacobsthalQueue.Fixed
open Flow
noncomputable section

theorem half_integral_cont {Q : Pair} {ref : Bool→ℝ→ℝ} {D K : ℝ} (hD : 1≤D)
    (hK : 0≤K) (hf : PairCont Q)
    (fix : ∀ i r x, x∈Icc 1 D → Q i r x=step Q i r x)
    (bounded : ∀ i r x, x∈Icc 1 D → |Q i r x|≤K)
    (hcont : ∀ i,ContinuousOn (ref i) (Ioi 0))
    {H : ℝ} (hH : 0<H) (dec : ∀ i s, 1≤s → |ref i s-1| ≤ H*exp (-s)) (i : Bool) :
    ContinuousOn (fun x => ∫ r in Ioi 0,dens Q ref i x r) (Icc 1 D) := by
  obtain ⟨M,hMi,hpt⟩ := strip_majorant hD hK hf fix bounded hH dec i
  have hcj : ContinuousOn (fun v : ℝ×ℝ => dens Q ref i v.2 v.1) quadrant := by
    have h := cut_joint_cont hf _ _ (hcont false) (hcont true)
    cases i
    · exact h.1
    · exact h.2
  intro x hx
  apply continuousWithinAt_of_dominated (bound:=M)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    exact hcj.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr => ⟨hr,zero_lt_one.trans_le hy.1⟩
  · filter_upwards [self_mem_nhdsWithin] with y hy
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
    exact (hpt y hy r hr).1
  · exact hMi
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
    have hc : ContinuousOn (fun y : ℝ => dens Q ref i y r) (Icc 1 D) :=
      hcj.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy => ⟨hr,zero_lt_one.trans_le hy.1⟩
    exact hc x hx

theorem restrict_cut {a : ℝ} (ha : 0≤a) (g : ℝ→ℝ) :
    (∫ r in Ioi 0,if a<r then g r else 0) = ∫ r in Ioi a,g r := by
  change (∫ r in Ioi 0,(Ioi a).indicator g r) = _
  rw [setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi ha)]

theorem area_two_halves (Q : Pair) (ref : Bool→ℝ→ℝ) {b : ℝ} (hb : 0≤b) :
    Area Q (ref false) (ref true) b = (∫ r in Ioi 0,dens Q ref false b r) +
      ∫ r in Ioi 0,dens Q ref true b r := by
  simp only [dens,Bool.false_eq_true,ite_false,ite_true,cutE,cutO]
  rw [restrict_cut (show 0≤2*b by linarith),restrict_cut hb];rfl

theorem area_cont {Q : Pair} {ref : Bool→ℝ→ℝ} {D K : ℝ} (hD : 1≤D)
    (hK : 0≤K) (hf : PairCont Q)
    (fix : ∀ i r x, x∈Icc 1 D → Q i r x=step Q i r x)
    (bounded : ∀ i r x, x∈Icc 1 D → |Q i r x|≤K)
    (hcont : ∀ i,ContinuousOn (ref i) (Ioi 0))
    {H : ℝ} (hH : 0<H) (dec : ∀ i s, 1≤s → |ref i s-1| ≤ H*exp (-s)) :
    ContinuousOn (Area Q (ref false) (ref true)) (Icc 1 D) := by
  apply ((half_integral_cont hD hK hf fix bounded hcont hH dec false).add
    (half_integral_cont hD hK hf fix bounded hcont hH dec true)).congr
  intro x hx; exact area_two_halves Q ref (zero_le_one.trans hx.1)

end
end JacobsthalQueue.Fixed