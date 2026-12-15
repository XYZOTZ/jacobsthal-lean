import JacobsthalResearch.MovingScale

open Filter Real OAI.Erdos970 NumberTheoryLean FinitePathGeometry
open scoped Topology

namespace JacobsthalResearch.Moving
noncomputable section

variable {ι : Type*} {l : Filter ι} {Z Y : ι → ℝ}

def gain (i : Side) (Y z : ℝ) (A : ℕ → ℤ) :=
  Sieve.σ i * ((N Y z A:ℝ)/Y - Sieve.V z * Sieve.model i (s Y z)) / Sieve.rate z

def rounding (i : Side) (Y z : ℝ) :=
  Sieve.V z / (Sieve.B z * Sieve.rate z) *
    (Sieve.σ i * Sieve.B z *
      (Sieve.model i (s Y z) - Sieve.model i (Sieve.s ⌊Y⌋₊ z))) +
    (1/z) / Sieve.rate z

theorem rounding_limit (i : Side) (hz : Tendsto Z l atTop) (hp : ∀ᶠ t in l, 0 < Y t)
    (hy : Tendsto (fun t => s (Y t) (Z t)) l (𝓝 2)) :
    Tendsto (fun t => rounding i (Y t) (Z t)) l (𝓝 0) := by
  have ht := tendsto_atTop_mono' l ((length_above hz hp hy).mono fun _ h => h.le) hz
  have hm := model_difference i (floor_growth hz hp hy) hy (floor_shift hz ht)
  have hh := ((Sieve.large_product_limit.comp hz).mul hm).add (fine_scale.comp hz)
  rw [mul_zero,mul_zero,zero_add] at hh
  exact hh

theorem gain_compare (i : Side) {Y z : ℝ} (hz : 1 < z) (hy : z < Y)
    (hB : 0 < Sieve.B z) (hr : 0 < Sieve.rate z) (A : ℕ → ℤ) :
    Sieve.gain i ⌊Y⌋₊ z (Paper.residue A) - rounding i Y z ≤ gain i Y z A := by
  have hd : |Sieve.σ i * ((N Y z A:ℝ)/Y - (N Y z A:ℝ)/(⌊Y⌋₊:ℝ))| ≤ 1/z := by
    rw [abs_mul,show |Sieve.σ i| = 1 by cases i <;> norm_num [Sieve.σ],one_mul]
    exact count_ratio hz hy A
  have hn : N Y z A = Sieve.N ⌊Y⌋₊ z (Paper.residue A) := Paper.count_eq _ _ _
  have h₁ : Sieve.V z / (Sieve.B z * Sieve.rate z) *
      (Sieve.σ i * Sieve.B z *
        (Sieve.model i (s Y z) - Sieve.model i (Sieve.s ⌊Y⌋₊ z))) =
      Sieve.σ i * (Sieve.V z * Sieve.model i (s Y z) -
        Sieve.V z * Sieve.model i (Sieve.s ⌊Y⌋₊ z)) / Sieve.rate z := by
    field_simp
  rw [Sieve.gain, ← hn, rounding,h₁,gain,← add_div,← sub_div,div_le_div_iff_of_pos_right hr]
  linarith only [(abs_le.mp hd).1]

/-- 允许实数长度。余数选择可以依赖于长度、截断参数和序列位置。 -/
theorem gain_bound (i : Side) (hz : Tendsto Z l atTop) (hp : ∀ᶠ t in l, 0 < Y t)
    (hy : Tendsto (fun t => s (Y t) (Z t)) l (𝓝 2))
    (b : ℝ) (hb : b < Sieve.d i * Paper.Kmax) :
    ∀ᶠ t in l, ∀ A : ℕ → ℤ, b < gain i (Y t) (Z t) A := by
  obtain ⟨v,hv,hv',he,_⟩ := Paper.Kmax_attained
  obtain ⟨b',hl,hu⟩ := exists_between hb
  rw [← he,Paper.K_eq] at hu
  have h₁ := Sieve.all_sequences hz (floor_growth hz hp hy)
    (fun z y => ∀ A : ℕ → ℕ, b' ≤ Sieve.gain i y z A)
    (fun _ h => Sieve.gain_bound ⟨v,hv.le,hv'⟩ i h b' hu)
  filter_upwards [h₁,(rounding_limit i hz hp hy).eventually_lt_const (sub_pos.mpr hl),
    hz.eventually_gt_atTop 1, length_above hz hp hy,
    hz.eventually (Sieve.B_tendsto.eventually_gt_atTop 0),hz.eventually Sieve.rate_pos]
      with t hgain he' hZ hY hB hr
  intro A
  exact lt_of_lt_of_le (by linarith only [hgain (Paper.residue A),he'])
    (gain_compare i hZ hY hB hr A)

/-- 式 (1626) 的实数长度版本，使用整族系数的最大值。 -/
theorem theorem199 (hz : Tendsto Z l atTop) (hp : ∀ᶠ t in l, 0 < Y t)
    (hy : Tendsto (fun t => s (Y t) (Z t)) l (𝓝 2)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in l, ∀ A : ℕ → ℤ,
      Paper.V (Z t) * Paper.f₀ (s (Y t) (Z t)) +
        (Paper.Kmax - ε) * log (log (Z t))/(log (Z t))^2 ≤ (N (Y t) (Z t) A:ℝ)/Y t ∧
      (N (Y t) (Z t) A:ℝ)/Y t ≤ Paper.V (Z t) * Paper.F (s (Y t) (Z t)) -
        (Paper.Kmax - ε) * log (log (Z t))/(2*(log (Z t))^2) := by
  intro ε hε
  have hl := gain_bound .even hz hp hy (Paper.Kmax - ε) (by rw [Sieve.d,one_mul]; linarith)
  have hu := gain_bound .odd hz hp hy ((Paper.Kmax - ε)/2) (by rw [Sieve.d]; linarith)
  filter_upwards [hl,hu,hz.eventually Sieve.rate_pos,
    (tendsto_order.mp hy).1 1 (by norm_num),(tendsto_order.mp hy).2 3 (by norm_num)]
      with t he ho hr h₁ h₂
  intro A
  have h₃ := (lt_div_iff₀ hr).mp (he A)
  have h₄ := (lt_div_iff₀ hr).mp (ho A)
  have hf : Paper.f₀ (s (Y t) (Z t)) = Sieve.model .even (s (Y t) (Z t)) :=
    Paper.f_eq false h₁ h₂
  have hF : Paper.F (s (Y t) (Z t)) = Sieve.model .odd (s (Y t) (Z t)) :=
    Paper.f_eq true h₁ h₂
  rw [Paper.V_eq,hf,hF, mul_div_assoc (Paper.Kmax - ε), mul_comm 2 ((log (Z t))^2),
    ← div_div, mul_div_assoc (Paper.Kmax - ε)]
  simp only [Sieve.σ,Sieve.rate] at h₃ h₄
  constructor <;> linarith only [h₃,h₄]

end
end JacobsthalResearch.Moving
