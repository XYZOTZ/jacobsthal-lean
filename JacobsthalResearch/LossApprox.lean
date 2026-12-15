import JacobsthalResearch.LossRadial
import JacobsthalResearch.Occupation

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

-- 从上方逼近带符号的指标函数。参数 σ 取正负一可得到两个方向。
def envelope (K b d : ℝ) := max (b-K*max d 0) (-(K*max (-d) 0))

def envelopeLimit (b d : ℝ) := if d < 0 then b else if 0 < d then 0 else max b 0

theorem envelope_bound {K b : ℝ} (hK : 0 ≤ K) (hb : |b| ≤ 1) (d : ℝ) :
    |envelope K b d| ≤ 1 := by
  unfold envelope
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  apply abs_le.mpr
  constructor
  · rcases le_total d 0 with hd|hd
    · rw [max_eq_right hd, mul_zero, sub_zero]
      exact hl.trans (le_max_left _ _)
    · rw [max_eq_right (neg_nonpos.mpr hd), mul_zero, neg_zero]
      exact (show (-1:ℝ) ≤ 0 by norm_num).trans (le_max_right _ _)
  · exact max_le ((sub_le_self _ (by positivity)).trans hu)
      ((neg_nonpos.mpr (by positivity)).trans zero_le_one)

theorem envelope_major (K b d : ℝ) : (if d < 0 then b else 0) ≤ envelope K b d := by
  unfold envelope
  split_ifs with h
  · rw [max_eq_right h.le, mul_zero, sub_zero]
    exact le_max_left _ _
  · rw [max_eq_right (neg_nonpos.mpr (le_of_not_gt h)), mul_zero, neg_zero]
    exact le_max_right _ _

theorem envelope_tendsto (b d : ℝ) :
    Tendsto (fun K : ℝ => envelope K b d) atTop (𝓝 (envelopeLimit b d)) := by
  apply tendsto_const_nhds.congr'
  rcases lt_trichotomy d 0 with hd|hd|hd
  · filter_upwards [eventually_ge_atTop (-b/(-d))] with K hK
    have h := (div_le_iff₀ (neg_pos.mpr hd)).mp hK
    rw [envelopeLimit, ite_eq_left hd, envelope, max_eq_right hd.le, mul_zero, sub_zero,
      max_eq_left (neg_nonneg.mpr hd.le), max_eq_left (by linarith)]
  · filter_upwards with K
    simp [hd, envelopeLimit, envelope]
  · filter_upwards [eventually_ge_atTop (b/d)] with K hK
    have h := (div_le_iff₀ hd).mp hK
    rw [envelopeLimit, ite_eq_right (not_lt_of_ge hd.le), ite_eq_left hd, envelope,
      max_eq_left hd.le, max_eq_right (neg_nonpos.mpr hd.le), mul_zero, neg_zero,
      max_eq_right (by linarith)]

def index (x : ℝ × ℝ) := (x.1/2) / max 1 x.2
def amount (σ : ℝ) (x : ℝ × ℝ) := σ * (1 - log (min 3 (max 1 (index x))))
def distance (u : ℝ) (x : ℝ × ℝ) := x.1/2 - index x - u

theorem index_cont : Continuous index := by
  unfold index
  fun_prop (disch := intro x; positivity)

theorem amount_cont (σ : ℝ) : Continuous (amount σ) := by
  have hi := index_cont
  unfold amount
  fun_prop (disch := intro x; positivity)

theorem distance_cont (u : ℝ) : Continuous (distance u) := by
  have hi := index_cont
  unfold distance
  fun_prop

theorem amount_bound {σ : ℝ} (hs : |σ| ≤ 1) (x : ℝ × ℝ) : |amount σ x| ≤ 1 := by
  let t := min 3 (max 1 (index x))
  have h1 : 1 ≤ t := le_min (by norm_num) (le_max_left _ _)
  have h3 : t ≤ 3 := min_le_left _ _
  have hlog := log_le_sub_one_of_pos (zero_lt_one.trans_le h1)
  rw [amount,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans
    (show |1 - log t| ≤ 1 by rw [abs_le]; constructor <;> linarith [log_nonneg h1])

def upperTest (u σ K : ℝ) : Payoff := clip 12 (fun i x =>
  if i = .even then envelope K (amount σ x) (distance u x) + K⁻¹ else 0)

def limitTest (u σ : ℝ) : Payoff := clip 12 (fun i x =>
  if i = .even then envelopeLimit (amount σ x) (distance u x) else 0)

def dominator : Payoff := clip 12 (fun _ _ => 2)

theorem compact_upper (u σ K : ℝ) : Compact (upperTest u σ K) := by
  apply clip_compact (by norm_num)
  intro i
  cases i
  · simp only [ite_true, envelope]
    have ha := amount_cont σ
    have hd := distance_cont u
    fun_prop
  · simp only [reduceCtorEq, ite_false]
    exact continuous_const

theorem compact_dominator : Compact dominator :=
  clip_compact (by norm_num) (fun _ => continuous_const)

theorem upper_dom {σ K : ℝ} (hs : |σ| ≤ 1) (hK : 1 ≤ K) (u : ℝ) (i : Side) (x : ℝ × ℝ) :
    ‖upperTest u σ K i x‖ ≤ dominator i x := by
  have hc := (compactCutoff_spec 12).2.1 x
  rw [upperTest, dominator, clip, clip, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc.1]
  apply mul_le_mul_of_nonneg_left _ hc.1
  split_ifs
  · refine (abs_add_le _ _).trans ?_
    have h0 : 0 < K := zero_lt_one.trans_le hK
    rw [abs_of_pos (inv_pos.mpr h0)]
    linarith [envelope_bound h0.le (amount_bound hs x) (distance u x),
      inv_le_one_of_one_le₀ hK]
  · norm_num

theorem upper_lim (u σ : ℝ) (i : Side) (x : ℝ × ℝ) :
    Tendsto (fun K : ℝ => upperTest u σ K i x) atTop (𝓝 (limitTest u σ i x)) := by
  cases i
  · simpa only [upperTest, limitTest, clip, ite_true, add_zero] using
      ((envelope_tendsto (amount σ x) (distance u x)).add tendsto_inv_atTop_zero).const_mul
        (compactCutoff 12 x)
  · simp [upperTest, limitTest, clip]

theorem raw_limit_measurable (u σ : ℝ) : Measurable (rawTest (limitTest u σ)) := by
  apply measurable_of_tendsto_metrizable' (f := fun n : ℝ => rawTest (upperTest u σ n))
    atTop (fun n => rawTest_measurable (compact_upper u σ n).cont)
  apply tendsto_pi_nhds.mpr
  intro x
  exact upper_lim u σ (stateSide x.2) (exp x.1, stateRatio x.2)

theorem upper_integral {σ : ℝ} (hs : |σ| ≤ 1) (u : ℝ) :
    Tendsto (fun K : ℝ => average (upperTest u σ K)) atTop (𝓝 (average (limitTest u σ))) := by
  apply tendsto_integral_filter_of_dominated_convergence (rawTest dominator)
  · exact .of_forall fun K => (rawTest_measurable (compact_upper u σ K).cont).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with K hK
    exact .of_forall fun x => upper_dom hs hK u (stateSide x.2) (exp x.1, stateRatio x.2)
  · exact compact_dominator.integrable
  · exact .of_forall fun x => upper_lim u σ (stateSide x.2) (exp x.1, stateRatio x.2)

theorem limit_integrable {σ : ℝ} (hs : |σ| ≤ 1) (u : ℝ) :
    Integrable (rawTest (limitTest u σ)) (limitingMeasure 2) := by
  apply compact_dominator.integrable.mono' (raw_limit_measurable u σ).aestronglyMeasurable
  filter_upwards with x
  apply le_of_tendsto (upper_lim u σ (stateSide x.2) (exp x.1, stateRatio x.2)).norm
  filter_upwards [eventually_ge_atTop (1:ℝ)] with K hK
  exact upper_dom hs hK u _ _

end
end JacobsthalResearch.Occupation
