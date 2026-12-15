import JacobsthalResearch.Family
import JacobsthalResearch.CostMass
import JacobsthalShift.Estimates.SourceReferenceRemainders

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
open ReferenceCutoffRecurrence ReferenceSourcePrimeSets ReferenceMertens ReferenceEulerRecurrence ReferencePruning
open ReferenceProductsBasics ReferenceLocalResidual ReferenceDifferentiation SourceNodeCoordinates
open SharpGlobalResidual ReferenceSourceDecomposition DerivativeWeights

variable {ι : Type*} {l : Filter ι} {v : ι → ℝ} {Z : ι → Node} {d : ℝ}

theorem reference_product_split {v b : ℝ} (hv : 1 < v) (hb : 2 < b) (cl : Bool) :
    referenceProduct v b cl = referenceProduct v 2 true * referenceProduct (v^2) (b/2) cl := by
  simp only [referenceProduct_eq_survivor, sourcePrimes_partition hv hb, sourcePrimes_boundary]
  rw [← high_eq_source hv]
  unfold survivorProduct
  rw [Finset.prod_union (above_disjoint (highPrimes_above_boundary hv cl)), mul_comm]

theorem prefactor_norm {z : Node} (hi : z.side = .even) (hl : 199/100 ≤ z.ratio)
    (hc : Consistent z) : sourcePrefactor z.ratio * norm z = z.cutoff ^ 2 := by
  have hs : Valid z.side z.ratio := by rw [hi]; change 198/100 ≤ z.ratio; linarith
  have h1 : 1 < z.ratio := by linarith
  have hp := phiEven_pos h1
  have hr : 0 < z.ratio := by linarith
  rw [sourcePrefactor, norm, node_gap_eq hs hc rfl, hi, weight]
  field_simp

theorem Family.residual_limit (h : Family l v Z d) :
    Tendsto (fun t => (Z t).cutoff^2 * signedSum (v t) (Z t) (sourceResidual (v t))) l (𝓝 0) := by
  let sc : Scale := ⟨2, 1, by norm_num, by norm_num, le_rfl⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨B,V,_,_,hr⟩ := sharp_signed_residual d (ε/2) h.hd (by positivity)
  filter_upwards [h.hb.eventually_ge_atTop B, h.hv.eventually_ge_atTop V, h.good] with t hb hv hg
  obtain ⟨hl,hi,h1,h2,hz⟩ := hg
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact (hr _ _ hb hv hl _ hi h1 h2 hz rfl).trans_lt (by linarith)

theorem Family.boundary_limit (h : Family l v Z d) :
    Tendsto (fun t => referenceProduct (v t) 2 true) l (𝓝 (1/2:ℝ)) := by
  simpa only [Function.comp_def, boundaryProduct_eq_referenceProduct] using
    boundaryProduct_tendsto_half.comp h.hv

variable [gate : Gate]

def referenceError (v : ℝ) (z : Node) : ℝ :=
  (z.cutoff/2)^2 * (polynomial (v^2) (sourcePrimes (v^2) (z.cutoff/2) z.closed)
    z.side (z.gap/2) - referenceProduct (v^2) (z.cutoff/2) z.closed * parentBenchmark z.side z.ratio)

theorem reference_error_eq {v : ℝ} {z : Node} (hv : 1 < v) (hb : 14 ≤ z.cutoff)
    (hi : z.side = .even) (hl : 199/100 ≤ z.ratio) (hu : z.ratio ≤ 23/10) (hc : Consistent z) :
    referenceError v z =
      (z.cutoff^2 * signedSum v z (sourceResidual v))/(4 * referenceProduct v 2 true) +
      sourcePrefactor z.ratio / 4 * (norm z * (signedSum v z baseReward -
        signedSum v z (lossReward v))) := by
  obtain ⟨hs,hr,hg,_⟩ := source_node_bounds (by linarith : 0 < z.cutoff) z hi hl hu hc rfl
  have h2 : 2 < z.cutoff := by linarith
  have hp : 0 < referenceProduct v 2 true := availableProduct_pos _ _ _
  have he := restricted_decomposition hv hs hr hc h2 (large_not_outside (hb.trans hg))
  rw [nodeBenchmark, reference_product_split hv h2] at he
  rw [show sourcePrefactor z.ratio / 4 * (norm z * (signedSum v z baseReward -
        signedSum v z (lossReward v))) = z.cutoff^2 / 4 * (signedSum v z baseReward -
        signedSum v z (lossReward v)) by rw [← prefactor_norm hi hl hc]; ring]
  unfold referenceError
  field_simp
  linear_combination 4 * he

theorem Family.reference_limit (h : Family l v Z d)
    (hr : Tendsto (fun t => (Z t).ratio) l (𝓝 2)) :
    Tendsto (fun t => referenceError (v t) (Z t)) l
      (𝓝 (exp eulerMascheroniConstant * (gate.u * boundaryI gate.u / meanCost))) := by
  let sc : Scale := ⟨2, 1, by norm_num, by norm_num, le_rfl⟩
  have hp : Tendsto (fun t => sourcePrefactor (Z t).ratio) l (𝓝 (exp eulerMascheroniConstant)) := by
    simpa only [Function.comp_def, sourcePrefactor_two] using sourcePrefactor_continuousAt.tendsto.comp hr
  have ht := (h.residual_limit.div (h.boundary_limit.const_mul 4) (by norm_num)).add
    ((hp.div_const 4).mul h.correction_limit)
  rw [zero_div, zero_add, Cost.costMass_eq, show exp eulerMascheroniConstant / 4 *
    (4 * (gate.u * boundaryI gate.u) / meanCost) = exp eulerMascheroniConstant *
      (gate.u * boundaryI gate.u / meanCost) by ring] at ht
  apply ht.congr'
  filter_upwards [h.hb.eventually_ge_atTop 14, h.hv.eventually_gt_atTop 1, h.good] with t hb hv hg
  exact (reference_error_eq hv hb hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2).symm

end
end JacobsthalResearch.Occupation
