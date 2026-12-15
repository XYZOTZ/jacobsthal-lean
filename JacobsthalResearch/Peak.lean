import JacobsthalResearch.Supplement
import JacobsthalResearch.PrimeCover

open Filter Real Set
open scoped Asymptotics

namespace JacobsthalResearch.Paper
noncomputable section

def Kmax : ℝ := sSup (K '' Icc (2:ℝ) 3)

theorem Kmax_attained :
    ∃ v : ℝ, 2 < v ∧ v < 3 ∧ K v = Kmax ∧
      (∀ u : ℝ, 2 ≤ u → u ≤ 3 → K u ≤ Kmax) ∧
      2.17535032556622 < Kmax ∧ Kmax < 2.17535032556623 := by
  obtain ⟨v,hv,hv',_,hm,hl,hu⟩ := Precision.maximizer
  have h₁ : 2 < v := by linarith
  have h₂ : v < 3 := by linarith
  have hle (u : ℝ) (h : 2 ≤ u) (h' : u ≤ 3) : K u ≤ K v := by
    rcases eq_or_ne u v with rfl | hn
    · exact le_rfl
    · exact (hm u h h' hn).le
  have hg : IsGreatest (K '' Icc (2:ℝ) 3) (K v) := by
    refine ⟨⟨v,⟨h₁.le,h₂.le⟩,rfl⟩,?_⟩
    rintro _ ⟨u,⟨h,h'⟩,rfl⟩
    exact hle u h h'
  have he : K v = Kmax := hg.csSup_eq.symm
  exact ⟨v,h₁,h₂,he,fun u h h' => (hle u h h').trans_eq he,hl.trans_eq he,he.symm.trans_lt hu⟩

/-- 直接使用整族的最大系数。相同的 δ 和 z₀ 可用于整个固定分界族。 -/
theorem theorem199_peak :
    ∀ ε : ℝ, 0 < ε → ∃ δ z₀ : ℝ, 0 < δ ∧ 1 < z₀ ∧
    ∀ z : ℝ, z₀ ≤ z → ∀ Y : ℕ, |s Y z - 2| < δ → ∀ A : ℕ → ℤ,
      V z * f₀ (s Y z) + (Kmax - ε) * log (log z)/(log z)^2 ≤ (N Y z A:ℝ)/Y ∧
      (N Y z A:ℝ)/Y ≤ V z * F (s Y z) - (Kmax - ε) * log (log z)/(2*(log z)^2) := by
  obtain ⟨v,hv,hv',he,_⟩ := Kmax_attained
  rw [← he]
  exact theorem199 v hv.le hv'

def lengthScale (α : ℝ) (k : ℕ) : ℝ :=
  (k:ℝ)^2 / ((log k)^α * log (log k)^2)

theorem compare_scales {α β : ℝ} (h : α < β) :
    lengthScale β =o[atTop] lengthScale α := by
  have ht : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := tendsto_log_atTop.comp ht
  apply Asymptotics.IsLittleO.of_tendsto_div_atTop
  apply ((tendsto_rpow_atTop (sub_pos.mpr h)).comp hl).congr'
  filter_upwards [ht.eventually_gt_atTop 1,hl.eventually_gt_atTop 1] with k hk hlog
  have hk' : 0 < (k:ℝ) := zero_lt_one.trans hk
  have hv : 0 < log (k:ℝ) := log_pos hk
  have hv' : 0 < log (log (k:ℝ)) := log_pos hlog
  simp only [Function.comp_apply,lengthScale,rpow_sub hv]
  field_simp

/-- 每个严格小于 Kmax - 2 的实数指数都能取为小 o 的指数。 -/
theorem h_littleO {α : ℝ} (ha : α < Kmax - 2) :
    (fun k : ℕ => (h k : ℝ)) =o[atTop] lengthScale α := by
  obtain ⟨v,hv,hv',he,_,hl,_⟩ := Kmax_attained
  obtain ⟨C,hc,hc'⟩ := exists_between (show max 0 (α+2) < Kmax by
    rw [max_lt_iff]; constructor <;> linarith)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hc
  have hk : C < coefficient v := hc'.trans_eq he.symm
  exact (Sieve.h_power hv.le hv' h₁ hk).trans_isLittleO (compare_scales (by linarith : α < C-2))

theorem h_littleO_refined :
    (fun k : ℕ => (h k : ℝ)) =o[atTop]
      (fun k : ℕ => (k:ℝ)^2 /
        ((log k)^((17535032556622/100000000000000:ℚ):ℝ) * log (log k)^2)) := by
  obtain ⟨_,_,_,_,_,hl,_⟩ := Kmax_attained
  apply h_littleO
  norm_num
  linarith

/-- 给出实际整数长度，常数 ε 可任意小，起点和模数仍在最内层量化。 -/
theorem floor_bound {α ε : ℝ} (ha : α < Kmax - 2) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, OAI.Erdos970.NumberTheoryLean.Targets.IsJacobsthalBound k
      ⌊ε * lengthScale α k⌋₊ := by
  have ht : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [(h_littleO ha).def he,ht.eventually_gt_atTop 1] with k hh hk
  have hp : 0 ≤ lengthScale α k := by
    have hv : 0 < log (k:ℝ) := log_pos hk
    unfold lengthScale
    positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg hp] at hh
  exact (bound_iff_h_le _ _).mpr (Nat.le_floor hh)

/-- 无隐含常数的原指数版本，区间长度取下整。 -/
theorem explicit_intervals :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
      ∀ b : ℤ, ∃ i : ℕ,
        i < ⌊(k:ℝ)^2 / ((log k)^((3507/20000:ℚ):ℝ) * log (log k)^2)⌋₊ ∧
        Nat.Coprime (b+i).natAbs n := by
  obtain ⟨_,_,_,_,_,hl,_⟩ := Kmax_attained
  have ha : ((3507/20000:ℚ):ℝ) < Kmax - 2 := by norm_num; linarith
  simpa only [one_mul,lengthScale,OAI.Erdos970.NumberTheoryLean.Targets.IsJacobsthalBound]
    using floor_bound ha zero_lt_one

/-- k 个任意素数的覆盖长度，包括大于任意预设界的素数。 -/
theorem arbitrary_prime_cover {α ε : ℝ} (ha : α < Kmax - 2) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ b : ℤ, ∀ m : ℕ,
      CanCover k m b → m < ⌊ε * lengthScale α k⌋₊ := by
  filter_upwards [floor_bound ha he] with k hk
  exact fun b m hm => ((canCover_iff k m b).mp hm).trans_le ((bound_iff_h_le _ _).mp hk)

end
end JacobsthalResearch.Paper
