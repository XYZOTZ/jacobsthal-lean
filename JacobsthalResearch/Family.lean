import JacobsthalResearch.BaseOccupation
import JacobsthalResearch.LossPaths

open Real Filter Set MeasureTheory
open scoped Topology ENNReal
open OAI.Erdos970 NumberTheoryLean
open FinitePathGeometry FinitePathMeasures PrimeHistories PrimeBinMembership
open PrimeOccupationDensity OccupationDensityIntegral InvariantInverseWeights
open CompactLogOccupationTest NormalizedOccupationLimit
open ErdosCorrectionLimit ErdosCorrectionOccupation ErdosContinuousAnomaly
open Erdos970Dependency.StateKernelInvariance Erdos970Dependency.OrdinaryKernelInvariance
open Erdos970Dependency.InvariantDensities Erdos970Dependency.InvariantCostBound
open ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.PrimePrefixTail

namespace JacobsthalResearch.Occupation
noncomputable section
attribute [local instance] Classical.propDecidable
open ActualPrimeHigh SourceNodeCoordinates UncappedCompactMass
open LiteralPrimeOccupation LiteralUniformPrimeTail ActualBoundaryDomain SourceLowRemoval BuchstabBridge

variable {ι : Type*} {l : Filter ι} {v : ι → ℝ} {Z : ι → Node} {d : ℝ}

structure Family (l : Filter ι) (v : ι → ℝ) (Z : ι → Node) (d : ℝ) : Prop where
  hd : 0 < d
  hv : Tendsto v l atTop
  hb : Tendsto (fun t => (Z t).cutoff) l atTop
  good : ∀ᶠ t in l, log (Z t).cutoff ≤ d * log (v t) ∧ (Z t).side = .even ∧
    199/100 ≤ (Z t).ratio ∧ (Z t).ratio ≤ 23/10 ∧ Consistent (Z t)

theorem Family.compact_limit (h : Family l v Z d) {H : Payoff} (hH : Compact H) :
    Tendsto (fun t => norm (Z t) * total H (v t) (Z t)) l (𝓝 (average H)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨B,V,_,_,hl⟩ := hH.limit d (ε/2) h.hd (by positivity)
  filter_upwards [h.hb.eventually_ge_atTop B,h.hv.eventually_ge_atTop V,h.good] with t hb hv hg
  obtain ⟨hc,hi,h1,h2,hz⟩ := hg
  rw [Real.dist_eq]
  exact (hl _ _ hb hv hc _ hi h1 h2 hz rfl).trans_lt (by linarith)

theorem norm_nonneg {z : Node} (hi : z.side = .even) (hl : 199/100 ≤ z.ratio) : 0 ≤ norm z := by
  have hs : Valid z.side z.ratio := by rw [hi]; change 198/100 ≤ z.ratio; linarith
  exact div_nonneg (sq_nonneg _) (weight_pos hs).le

variable [gate : Gate]

theorem Family.loss_upper (h : Family l v Z d) {σ : ℝ} (hs : |σ| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in l, σ * (norm (Z t) * signedSum (v t) (Z t) (lossReward (v t))) <
      σ * (4 * boundaryLoss gate.u / costMass) + ε := by
  let b := σ * (4 * boundaryLoss gate.u / costMass) + ε
  have hlim := upper_average gate.h₂ gate.h₃ hs
  have hb : σ * (4 * boundaryLoss gate.u) / costMass < b := by dsimp [b]; rw [mul_div_assoc]; linarith
  obtain ⟨K,hK,havg⟩ := ((eventually_gt_atTop (0:ℝ)).and ((tendsto_order.mp hlim).2 b hb)).exists
  have hap := (tendsto_order.mp (h.compact_limit (compact_upper gate.u σ K))).2 b havg
  filter_upwards [h.hb.eventually_ge_atTop 14,h.hv.eventually_gt_atTop 1,h.good,hap,
    h.hv.eventually (eventually_prime_error hK)] with t hb hv hg hval he
  obtain ⟨_,hi,h1,h2,hz⟩ := hg
  rw [mul_left_comm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (sum_le_upper hv hK hs he hb hi h1 h2 hz) (norm_nonneg hi h1)) hval

theorem Family.loss_limit (h : Family l v Z d) :
    Tendsto (fun t => norm (Z t) * signedSum (v t) (Z t) (lossReward (v t))) l
      (𝓝 (4 * boundaryLoss gate.u / costMass)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.loss_upper (by norm_num : |(1:ℝ)| ≤ 1) hε,
    h.loss_upper (by norm_num : |(-1:ℝ)| ≤ 1) hε] with t hp hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

omit gate in
theorem base_tail {z : Node} (v K : ℝ) (hb : 4 ≤ z.cutoff) (hi : z.side = .even)
    (hl : 199/100 ≤ z.ratio) (hu : z.ratio ≤ 23/10) (hc : Consistent z) :
    |total baseTest v z - total (clip K baseTest) v z| ≤
      sieveA * exp 3 * (∑ ps ∈ uncappedPrefixes v 2 z,
        prefixWeight ps * tailListReward (1/2) K v z ps) := by
  obtain ⟨hs,hr,_,_⟩ := source_node_bounds (by linarith : 0 < z.cutoff) z hi hl hu hc rfl
  rw [abs_of_nonneg (sub_nonneg.mpr (clip_base_le K v z))]
  unfold total
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ps hp
  have ha : uncappedAllowed v 2 z ps := (Finset.mem_filter.mp hp).2
  have hg := boundary_gap_ge_two (source_boundary_domain hb le_rfl z hi hl hu hc rfl ha)
  have hrat := uncapped_terminal_ratio_le_gap (by norm_num) hr hs hc (by linarith) ha
  rw [← mul_sub, mul_left_comm (sieveA * exp 3)]
  apply mul_le_mul_of_nonneg_left _ (prefixWeight_nonneg ps)
  unfold tailListReward clip baseTest
  split_ifs with h
  · exact (sub_le_self _ (mul_nonneg ((compactCutoff_spec K).2.1 _).1
      (base_pos _ _).le)).trans ((le_abs_self _).trans (base_exp _ _))
  · have hk := le_of_not_gt h
    rw [(compactCutoff_spec K).2.2.1 _ _ hg hk hrat.1.le (hrat.2.trans hk),one_mul,sub_self,mul_zero]

omit gate in
theorem Family.base_limit (h : Family l v Z d) :
    Tendsto (fun t => norm (Z t) * signedSum (v t) (Z t) baseReward) l
      (𝓝 (4 * (8/3) / costMass)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C := sieveA * exp 3
  have hc : 0 < C := mul_pos sieveA_pos (exp_pos _)
  have hs := scaleConstant_pos
  have he3 : 0 < ε/3 := by positivity
  obtain ⟨M₀,B,V,_,_,ht⟩ := actual_uniform_original_prime_tail d (1/2) (ε/3/(scaleConstant*C))
    h.hd (by norm_num) (by positivity)
  have hk : Tendsto (fun m : ℕ => 3*((m:ℝ)+1)) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  obtain ⟨m,hm,havg⟩ := ((eventually_ge_atTop M₀).and (hk.eventually
    ((Metric.tendsto_nhds.mp Occupation.base_limit) _ he3))).exists
  let K := 3*((m:ℝ)+1)
  have hkl := h.compact_limit (clip_compact (by dsimp [K]; positivity : 0 < K) baseTest_cont)
  filter_upwards [h.hb.eventually_ge_atTop B,h.hb.eventually_ge_atTop 4,h.hv.eventually_ge_atTop V,
    h.good,(Metric.tendsto_nhds.mp hkl) _ he3] with t hb h4 hv hg hf
  obtain ⟨hcomp,hi,h1,h2,hz⟩ := hg
  have htail := ht m hm _ _ hb hv 2 (by norm_num) (by linarith) hcomp _ hi h1 h2 hz rfl
  have hnorm : norm (Z t) ≤ scaleConstant * (Z t).cutoff^2 :=
    node_scale_upper (by linarith) _ hi h1 h2 hz rfl
  have ha : dist (norm (Z t) * total baseTest (v t) (Z t))
      (norm (Z t) * total (clip K baseTest) (v t) (Z t)) ≤ ε/3 := by
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (norm_nonneg hi h1)]
    apply (mul_le_mul hnorm (base_tail (v t) K h4 hi h1 h2 hz) (abs_nonneg _) (by positivity)).trans
    have hmul := (le_div_iff₀ (mul_pos hs hc)).mp htail
    dsimp [C,K] at hmul ⊢
    convert hmul using 1
    ring
  rw [base_summed h4 hi h1 h2 hz]
  apply lt_of_le_of_lt (dist_triangle _ (norm (Z t) * total (clip K baseTest) (v t) (Z t)) _)
  have hdist := dist_triangle (norm (Z t) * total (clip K baseTest) (v t) (Z t))
    (average (clip K baseTest)) (4 * (8/3) / costMass)
  change dist (average (clip K baseTest)) (4 * (8/3) / costMass) < ε/3 at havg
  linarith

theorem Family.correction_limit (h : Family l v Z d) :
    Tendsto (fun t => norm (Z t) * (signedSum (v t) (Z t) baseReward -
      signedSum (v t) (Z t) (lossReward (v t)))) l
      (𝓝 (4 * (gate.u * boundaryI gate.u) / costMass)) := by
  simp_rw [mul_sub]
  convert h.base_limit.sub h.loss_limit using 2
  rw [← boundaryLoss_eq (show 1 ≤ gate.u by linarith [gate.h₂])]
  ring

end
end JacobsthalResearch.Occupation
