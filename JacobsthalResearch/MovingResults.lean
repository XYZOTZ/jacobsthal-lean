import JacobsthalResearch.MovingReference
import JacobsthalResearch.MovingGain

open Real Filter OAI.Erdos970 NumberTheoryLean FinitePathGeometry
open scoped Topology

namespace JacobsthalResearch.Moving
noncomputable section

variable {ι : Type*} {l : Filter ι} {Z Y a : ι → ℝ} {a₀ : ℝ}

def referenceGain (u : ℝ) (up : Bool) (a Y z : ℝ) :=
  Sieve.σ (Paper.side up) * (Sieve.V (Sieve.w z) * root u up a Y z -
    Sieve.V z * Sieve.model (Paper.side up) (s Y z)) / Sieve.rate z

def signedDifference (u : ℝ) (up : Bool) (a Y z : ℝ) (A : ℕ → ℤ) :=
  Paper.σ up * (Paper.B z)^2 *
    ((N Y z A:ℝ) / (Y * Paper.V (Paper.w z)) - root u up a Y z)

/-- 式 (1632) 对趋于任意实数的位移仍然成立。 -/
theorem reference_limit (g : Gate) (up : Bool) (hz : Tendsto Z l atTop)
    (hy : Tendsto (fun t => s (Y t) (Z t)) l (𝓝 2)) (ha : Tendsto a l (𝓝 a₀)) :
    Tendsto (fun t => referenceGain g.u up (a t) (Y t) (Z t)) l
      (𝓝 (Sieve.d (Paper.side up) * (coefficient g.u - a₀))) := by
  let i := Paper.side up
  have ht := ((Sieve.small_product_limit.comp hz).mul
    (raw_limit g up hz (ratio_limit g.u hz hy ha))).add
      ((Sieve.large_product_limit.comp hz).mul (model_shift i g.u hz hy ha))
  rw [show (exp eulerMascheroniConstant)⁻¹ *
      (exp eulerMascheroniConstant * Sieve.d (Paper.side up) * (g.u * boundaryI g.u / meanCost)) +
      (exp eulerMascheroniConstant)⁻¹ * (exp eulerMascheroniConstant * Sieve.d i * (g.u-a₀)) =
      Sieve.d (Paper.side up) * (coefficient g.u - a₀) by
      dsimp only [i,coefficient]
      field_simp
      ring] at ht
  apply ht.congr'
  filter_upwards [hz.eventually (Sieve.B_tendsto.eventually_gt_atTop 0), hz.eventually Sieve.rate_pos]
    with t hb hr
  have hv := Sieve.V_pos (Sieve.w (Z t))
  dsimp only [referenceGain, Function.comp_apply, i]
  field_simp
  ring

theorem gain_difference (u : ℝ) (up : Bool) (a Y z : ℝ) (A : ℕ → ℤ)
    (hy : 0 < Y) (hb : 0 < Sieve.B z) (hr : 0 < Sieve.rate z) :
    gain (Paper.side up) Y z A - referenceGain u up a Y z =
      Sieve.V (Sieve.w z) / (Sieve.B z ^ 2 * Sieve.rate z) * signedDifference u up a Y z A := by
  have hv := Sieve.V_pos (Sieve.w z)
  rw [gain,referenceGain,signedDifference,Paper.V_eq,Paper.sigma_eq,
    show Paper.B = Sieve.B from rfl,show Paper.w = Sieve.w from rfl]
  field_simp
  ring

theorem remainder {u : ℝ} (hu : 2 ≤ u) (hu' : u < 3) (up : Bool)
    (hz : Tendsto Z l atTop) (hp : ∀ᶠ t in l, 0 < Y t)
    (hy : Tendsto (fun t => s (Y t) (Z t)) l (𝓝 2)) (ha : Tendsto a l (𝓝 a₀))
    {b : ℝ} (hb : b < Paper.gap u up a₀) :
    ∀ᶠ t in l, ∀ A : ℕ → ℤ, b < signedDifference u up (a t) (Y t) (Z t) A := by
  let g : Gate := ⟨u,hu,hu'⟩
  have hl : (exp eulerMascheroniConstant)⁻¹ * b +
      Sieve.d (Paper.side up) * (coefficient g.u - a₀) < Sieve.d (Paper.side up) * Paper.Kmax := by
    rw [inv_mul_eq_div, ← lt_sub_iff_add_lt, div_lt_iff₀ (exp_pos _)]
    rw [Paper.gap_eq] at hb
    change b < exp eulerMascheroniConstant * Sieve.d (Paper.side up) *
      (Paper.Kmax - coefficient g.u + a₀) at hb
    linarith
  obtain ⟨e,he,he'⟩ := exists_between hl
  have hm := ((Sieve.small_product_limit.comp hz).mul_const b).add (reference_limit g up hz hy ha)
  filter_upwards [hm.eventually_lt_const he,gain_bound (Paper.side up) hz hp hy e he',
    hp,hz.eventually (Sieve.B_tendsto.eventually_gt_atTop 0),hz.eventually Sieve.rate_pos]
    with t hx hg hY hB hr
  intro A
  have hd := lt_sub_iff_add_lt.mpr (hx.trans (hg A))
  rw [gain_difference g.u up _ _ _ _ hY hB hr] at hd
  exact lt_of_mul_lt_mul_left hd (div_pos (Sieve.V_pos _) (mul_pos (sq_pos_of_pos hB) hr)).le

/-- 实数长度、移动位移的引理 200。无需假设 a 从某一侧接近极限。 -/
theorem lemma200 {u : ℝ} (hu : 2 ≤ u) (hu' : u < 3) (up : Bool)
    (hz : Tendsto Z l atTop) (hp : ∀ᶠ t in l, 0 < Y t)
    (hy : Tendsto (fun t => s (Y t) (Z t)) l (𝓝 2)) (ha : Tendsto a l (𝓝 a₀)) :
    Tendsto (fun t => (Paper.B (Z t))^2 * error u up (a t) (Y t) (Z t)) l (𝓝 0) ∧
    (Paper.gap u up a₀ : EReal) ≤ liminf (fun t => ⨅ A : ℕ → ℤ,
      (signedDifference u up (a t) (Y t) (Z t) A : EReal)) l := by
  refine ⟨expansion hu hu' up hz (ratio_limit u hz hy ha), ?_⟩
  have hc : Tendsto (fun b : ℝ => (b : EReal)) (𝓝[<] Paper.gap u up a₀) (𝓝 (Paper.gap u up a₀ : EReal)) :=
    continuous_coe_real_ereal.continuousAt.continuousWithinAt
  refine le_of_tendsto hc ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [remainder hu hu' up hz hp hy ha hb] with t ht
  exact le_iInf (fun A => EReal.coe_le_coe_iff.mpr (ht A).le)

end
end JacobsthalResearch.Moving
