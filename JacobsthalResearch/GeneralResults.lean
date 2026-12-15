import JacobsthalResearch.GeneralArithmetic
import JacobsthalResearch.GeneralGain
import JacobsthalResearch.UniformSequences

open Real Filter OAI.Erdos970 NumberTheoryLean FinitePathGeometry
open scoped Topology

namespace JacobsthalResearch.Sieve
noncomputable section

/-- 依次选取固定的分界和正数 a。这里不需要任何对 a 一致的误差估计。 -/
theorem gain_bound (g : Gate) (i : Side) {Y : ℝ → ℕ} (h : Growth Y)
    (b : ℝ) (hb : b < d i * coefficient g.u) :
    ∀ᶠ z in atTop, ∀ A : ℕ → ℕ, b ≤ gain i (Y z) z A := by
  let k : Gate := ⟨min g.u (7/3), le_min g.h₂ (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  have hk : k.u ≤ 7/3 := min_le_right _ _
  have hcomp : coefficient g.u ≤ coefficient k.u := coefficient_truncate g.h₃.le
  have hd := d_pos i
  have ht : b < d i * coefficient k.u := hb.trans_le (mul_le_mul_of_nonneg_left hcomp hd.le)
  let a := min 1 ((d i * coefficient k.u - b)/(2 * d i))
  have ha : 0 < a := lt_min zero_lt_one (div_pos (sub_pos.mpr ht) (by positivity))
  have ha1 : a ≤ 1 := min_le_left _ _
  have hsmall : a * (2 * d i) ≤ d i * coefficient k.u - b :=
    (le_div_iff₀ (by positivity : 0 < 2 * d i)).mp (min_le_right _ _)
  apply gain_of_comparison k i (by linarith [k.h₂] : a < k.u) h
    (direct_comparison k hk i ha ha1 h)
  linarith

theorem uniform_comparison (g : Gate) (i : Side) {a : ℝ} (ha : 0 < a) (ha' : a < g.u)
    {Y : ℝ → ℕ} (h : Growth Y) : UniformComparison g i a Y := by
  intro ε hε
  filter_upwards [comparison_of_gain g i ha ha' h (gain_bound g i h)] with z hz
  exact fun A => (neg_nonpos.mpr hε.le).trans (hz A)

/-- 式 (1626) 在一个固定的 z 和 Y 上的两个方向。 -/
def bounds (u ε : ℝ) (z : ℝ) (Y : ℕ) : Prop :=
  ∀ A : ℕ → ℕ,
    V z * f₀ (s Y z) + (coefficient u - ε) * rate z ≤ (N Y z A : ℝ) / Y ∧
    (N Y z A : ℝ) / Y ≤ V z * LinearSieveFunctions.F BuchstabBridge.sieveA (s Y z) -
      (coefficient u - ε) * rate z / 2

theorem bounds_eventually (g : Gate) {Y : ℝ → ℕ} (h : Growth Y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in atTop, bounds g.u ε z (Y z) := by
  have he := gain_bound g .even h (coefficient g.u - ε) (by rw [d,one_mul]; linarith)
  have ho := gain_bound g .odd h ((coefficient g.u - ε)/2) (by rw [d]; linarith)
  filter_upwards [he, ho, rate_pos, (tendsto_order.mp h).2 4 (by norm_num)] with z hl hu hr hs
  intro A
  have hl' := (le_div_iff₀ hr).mp (hl A)
  have hu' := (le_div_iff₀ hr).mp (hu A)
  rw [σ, model_even hs.le] at hl'
  rw [σ, model, ReferenceDifferentiation.parentBenchmark] at hu'
  constructor <;> linarith only [hl',hu']

/-- 定理 199 的统一形式，对足够大的 z 及 s 在 2 的同一邻域内的全部 Y 成立。 -/
theorem theorem199_uniform {u ε : ℝ} (hu : 2 ≤ u) (hu' : u < 3) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ z : ℝ in atTop, ∀ y : ℕ, |s y z - 2| < δ → bounds u ε z y :=
  uniform_of_functions (bounds u ε) (fun _ h => bounds_eventually ⟨u,hu,hu'⟩ h hε)

variable {ι : Type*} {l : Filter ι} {Z : ι → ℝ} {Y : ι → ℕ}

/-- 定理 199，允许沿任意序列同时改变 z 与 Y。ε 先于所有指定余数。 -/
theorem theorem199 {u : ℝ} (hu : 2 ≤ u) (hu' : u < 3)
    (hz : Tendsto Z l atTop) (hy : Tendsto (fun t => s (Y t) (Z t)) l (𝓝 2)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in l, ∀ A : ℕ → ℕ,
      V (Z t) * f₀ (s (Y t) (Z t)) + (coefficient u - ε) * rate (Z t) ≤
        (N (Y t) (Z t) A : ℝ) / Y t ∧
      (N (Y t) (Z t) A : ℝ) / Y t ≤
        V (Z t) * LinearSieveFunctions.F BuchstabBridge.sieveA (s (Y t) (Z t)) -
          (coefficient u - ε) * rate (Z t) / 2 := by
  intro ε hε
  exact all_sequences hz hy (bounds u ε) (fun _ h => bounds_eventually ⟨u,hu,hu'⟩ h hε)

/-- 引理 200。第二式用任意正 ε 展开下极限，余数选择在统一门槛之后。 -/
theorem lemma200 (g : Gate) (i : Side) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/100)
    (hz : Tendsto Z l atTop) (hy : Tendsto (fun t => s (Y t) (Z t)) l (𝓝 2)) :
    Tendsto (fun t => (B (Z t))^2 * (P g i a (Y t) (Z t) -
      V (Z t) / V (w (Z t)) * model i (r g.u a (Y t) (Z t) / B (Z t)) -
      σ i * weight i (r g.u a (Y t) (Z t) / B (Z t)) / (r g.u a (Y t) (Z t))^2 *
        (g.u * boundaryI g.u / meanCost))) l (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in l, ∀ A : ℕ → ℕ,
      -ε ≤ σ i * (B (Z t))^2 * ((N (Y t) (Z t) A : ℝ) / ((Y t : ℝ) * V (w (Z t))) -
        P g i a (Y t) (Z t)) := by
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact all_sequences hz hy (fun z y => dist ((B z)^2 * (P g i a y z -
      V z / V (w z) * model i (r g.u a y z / B z) -
      σ i * weight i (r g.u a y z / B z) / (r g.u a y z)^2 *
        (g.u * boundaryI g.u / meanCost))) 0 < ε)
      (fun _ h => (Metric.tendsto_nhds.mp (expansion g i a h)) ε hε)
  · intro ε hε
    exact all_sequences hz hy (fun z y => ∀ A : ℕ → ℕ,
      -ε ≤ σ i * (B z)^2 * ((N y z A : ℝ) / ((y:ℝ) * V (w z)) - P g i a y z))
      (fun _ h => uniform_comparison g i ha (by linarith [g.h₂]) h ε hε)

/-- 固定正 a 时，真实计数最终在参考值的正确一侧。 -/
theorem reference_order (g : Gate) (i : Side) {a : ℝ} (ha : 0 < a) (ha' : a < g.u)
    (hz : Tendsto Z l atTop) (hy : Tendsto (fun t => s (Y t) (Z t)) l (𝓝 2)) :
    ∀ᶠ t in l, ∀ A : ℕ → ℕ,
      0 ≤ σ i * (B (Z t))^2 * ((N (Y t) (Z t) A : ℝ) / ((Y t : ℝ) * V (w (Z t))) -
        P g i a (Y t) (Z t)) :=
  all_sequences hz hy (fun z y => ∀ A : ℕ → ℕ,
    0 ≤ σ i * (B z)^2 * ((N y z A : ℝ) / ((y:ℝ) * V (w z)) - P g i a y z))
    (fun _ h => comparison_of_gain g i ha ha' h (gain_bound g i h))

/-- 使用扩展实数写出 (1631) 第二行，允许内层最小值随参数趋于正无穷。 -/
theorem lemma200_liminf (g : Gate) (i : Side) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/100)
    (hz : Tendsto Z l atTop) (hy : Tendsto (fun t => s (Y t) (Z t)) l (𝓝 2)) :
    0 ≤ liminf (fun t => ⨅ A : ℕ → ℕ,
      ((σ i * (B (Z t))^2 * ((N (Y t) (Z t) A : ℝ) / ((Y t : ℝ) * V (w (Z t))) -
        P g i a (Y t) (Z t)) : ℝ) : EReal)) l := by
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [reference_order g i ha (by linarith [g.h₂]) hz hy] with t ht
  exact le_iInf (fun A => EReal.coe_nonneg.mpr (ht A))

end
end JacobsthalResearch.Sieve
