import JacobsthalResearch.MovingScale

open Real Filter OAI.Erdos970 NumberTheoryLean FinitePathGeometry PrimeHistories PrimeBinMembership
open ReferenceSourcePrimeSets ReferenceMertens ReferenceProductsBasics
open scoped Topology

namespace JacobsthalResearch.Moving
noncomputable section
open Occupation

variable {ι : Type*} {l : Filter ι} {Z Y R a : ι → ℝ} {a₀ : ℝ}

def node (i : Side) (R z : ℝ) : Node :=
  ⟨i,R / Sieve.B z,2*R,2*Sieve.B z,true⟩

/-- 分析展开只需实际起始比例趋于 2。 -/
theorem family (i : Side) (hz : Tendsto Z l atTop)
    (hr : Tendsto (fun t => R t / Sieve.B (Z t)) l (𝓝 2)) :
    Family l (fun t => √(Sieve.w (Z t))) (fun t => node i (R t) (Z t)) 6 := by
  have hf := Sieve.general_family ⟨2,le_rfl,by norm_num⟩ i 1 Sieve.floor_square_growth
  refine ⟨by norm_num,hf.hv.comp hz,hf.hb.comp hz,?_⟩
  filter_upwards [(tendsto_order.mp hr).1 (199/100) (by norm_num),
    (tendsto_order.mp hr).2 (23/10) (by norm_num),
    hz.eventually (Sieve.B_tendsto.eventually_gt_atTop 0),hz.eventually hf.good]
    with t hlo hhi hb hg
  have hp : 0 < R t / Sieve.B (Z t) := by linarith
  refine ⟨hg.1, ?_, hlo.le, hhi.le, ?_⟩
  · change Valid i (R t / Sieve.B (Z t))
    cases i <;> rw [Valid] <;> linarith
  · change 2 * Sieve.B (Z t) = (2 * R t) / (R t / Sieve.B (Z t))
    rw [eq_div_iff hp.ne']
    field_simp

theorem raw_eq [g : Gate] (up : Bool) (a Y : ℝ) {z : ℝ}
    (hz : 1 < z) (hw : 1 < Sieve.w z) (hwt : Sieve.w z < z) :
    ErdosContinuousAnomaly.sideSign (Paper.side up) *
        referenceError (√(Sieve.w z)) (node (Paper.side up) (r g.u a Y z) z) =
      Sieve.σ (Paper.side up) * (Sieve.B z)^2 * (root g.u up a Y z -
        Sieve.V z / Sieve.V (Sieve.w z) * Sieve.model (Paper.side up) (r g.u a Y z / Sieve.B z)) := by
  have he : ErdosContinuousAnomaly.sideSign (Paper.side up) = Sieve.σ (Paper.side up) := by
    cases up <;> rfl
  rw [he, referenceError, sq_sqrt (by linarith)]
  simp only [node, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hp := (zero_lt_one.trans hw).le
  rw [sourcePrimes, referenceProduct, Sieve.W_power hz hw, availablePrimes_closed,
    primesBetween_eq_sdiff hp, closed_product_ratio hp hwt.le, root, @Paper.recurrence_eq g,
    Sieve.V, Sieve.V, ErdosInverseEuler.smallEuler_eq_primeProduct,
    ErdosInverseEuler.smallEuler_eq_primeProduct, mul_assoc]
  rfl

theorem raw_limit (g : Gate) (up : Bool) (hz : Tendsto Z l atTop)
    (hr : Tendsto (fun t => r g.u (a t) (Y t) (Z t) / Sieve.B (Z t)) l (𝓝 2)) :
    Tendsto (fun t => Sieve.σ (Paper.side up) * (Sieve.B (Z t))^2 *
      (root g.u up (a t) (Y t) (Z t) - Sieve.V (Z t) / Sieve.V (Sieve.w (Z t)) *
        Sieve.model (Paper.side up) (r g.u (a t) (Y t) (Z t) / Sieve.B (Z t)))) l
      (𝓝 (exp eulerMascheroniConstant * Sieve.d (Paper.side up) *
        (g.u * boundaryI g.u / meanCost))) := by
  let _ : ArithmeticGate := ⟨2,le_rfl,by norm_num⟩
  let _ : Window := Window.of Sieve.floor_square_growth (Paper.side up) 1 (by norm_num) le_rfl
  let _ : Gate := g
  have ht := (family (Paper.side up) hz hr).reference_limit hr (Paper.side up) (fun _ => rfl)
  have he : multiplier (Paper.side up) = Sieve.d (Paper.side up) := by cases up <;> rfl
  rw [he] at ht
  apply ht.congr'
  filter_upwards [hz.eventually_gt_atTop 1,hz.eventually (Sieve.w_tendsto.eventually_gt_atTop 1),
    hz.eventually Sieve.W_lt] with t hz' hw hwt
  exact @raw_eq g up _ _ _ hz' hw hwt

/-- 第一行允许任意移动参数，只要 r / B 趋于 2。 -/
theorem expansion {u : ℝ} (hu : 2 ≤ u) (hu' : u < 3) (up : Bool) (hz : Tendsto Z l atTop)
    (hr : Tendsto (fun t => r u (a t) (Y t) (Z t) / Paper.B (Z t)) l (𝓝 2)) :
    Tendsto (fun t => (Paper.B (Z t))^2 * error u up (a t) (Y t) (Z t)) l (𝓝 0) := by
  let g : Gate := ⟨u,hu,hu'⟩
  let i := Paper.side up
  change Tendsto (fun t => r g.u (a t) (Y t) (Z t) / Sieve.B (Z t)) l (𝓝 2) at hr
  have hd := (Sieve.modelD_cont i).tendsto.comp hr
  have ht := ((raw_limit g up hz hr).const_mul (Sieve.σ i)).sub
    (hd.mul_const (g.u * boundaryI g.u / meanCost))
  rw [Sieve.modelD_two,show Sieve.σ i * (exp eulerMascheroniConstant * Sieve.d (Paper.side up) *
      (g.u * boundaryI g.u / meanCost)) - Sieve.σ i * exp eulerMascheroniConstant * Sieve.d i *
      (g.u * boundaryI g.u / meanCost) = 0 by dsimp [i]; ring] at ht
  apply ht.congr'
  filter_upwards [(tendsto_order.mp hr).1 1 (by norm_num),(tendsto_order.mp hr).2 3 (by norm_num),
    hz.eventually (Sieve.B_tendsto.eventually_gt_atTop 0)] with t h₁ h₂ hb
  change _ = Paper.B (Z t)^2 * error g.u up (a t) (Y t) (Z t)
  unfold error
  dsimp only
  rw [Paper.V_eq,Paper.V_eq,show Paper.B = Sieve.B from rfl,
    Paper.f_eq up h₁ h₂,Paper.phi_eq up h₁ h₂,Paper.sigma_eq]
  simp only [Function.comp_apply, Sieve.modelD, div_pow, i, show Paper.w = Sieve.w from rfl,
    show Paper.I = boundaryI from rfl, show Paper.M = meanCost from rfl]
  rw [div_div_eq_mul_div]
  linear_combination (Sieve.B (Z t)^2 * (root g.u up (a t) (Y t) (Z t) -
    Sieve.V (Z t) / Sieve.V (Sieve.w (Z t)) * Sieve.model (Paper.side up)
      (r g.u (a t) (Y t) (Z t) / Sieve.B (Z t)))) * Sieve.σ_sq (Paper.side up)

theorem ratio_identity (u a Y : ℝ) {z : ℝ} (hz : 1 < z) (hw : 1 < Sieve.w z) :
    r u a Y z / Sieve.B z = s Y z + (u-a) / Sieve.B z := by
  have h := log_pos hz
  have h' := log_pos hw
  rw [r,show Paper.w = Sieve.w from rfl,s,Sieve.B]
  field_simp
  ring

theorem ratio_limit (u : ℝ) (hz : Tendsto Z l atTop)
    (hy : Tendsto (fun t => s (Y t) (Z t)) l (𝓝 2)) (ha : Tendsto a l (𝓝 a₀)) :
    Tendsto (fun t => r u (a t) (Y t) (Z t) / Sieve.B (Z t)) l (𝓝 2) := by
  have ht := hy.add ((ha.const_sub u).div_atTop (Sieve.B_tendsto.comp hz))
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [hz.eventually_gt_atTop 1,hz.eventually (Sieve.w_tendsto.eventually_gt_atTop 1)]
    with t hz' hw using (ratio_identity _ _ _ hz' hw).symm

theorem model_shift (i : Side) (u : ℝ) (hz : Tendsto Z l atTop)
    (hy : Tendsto (fun t => s (Y t) (Z t)) l (𝓝 2)) (ha : Tendsto a l (𝓝 a₀)) :
    Tendsto (fun t => Sieve.σ i * Sieve.B (Z t) *
      (Sieve.model i (r u (a t) (Y t) (Z t) / Sieve.B (Z t)) - Sieve.model i (s (Y t) (Z t)))) l
      (𝓝 (exp eulerMascheroniConstant * Sieve.d i * (u-a₀))) := by
  apply model_difference i hy (ratio_limit u hz hy ha)
  apply (ha.const_sub u).congr'
  filter_upwards [hz.eventually_gt_atTop 1,hz.eventually (Sieve.w_tendsto.eventually_gt_atTop 1),
    hz.eventually (Sieve.B_tendsto.eventually_gt_atTop 0)] with t hz' hw hb
  rw [ratio_identity _ _ _ hz' hw,add_sub_cancel_left,mul_div_cancel₀ _ hb.ne']

end
end JacobsthalResearch.Moving
