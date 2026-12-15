import JacobsthalResearch.MovingResults

open Real Filter Set
open scoped Topology

namespace JacobsthalResearch.Moving
noncomputable section

/-- 在紧集上同时选取邻域和门槛。 -/
theorem uniform_compact {K : Set ℝ} (hK : IsCompact K)
    (Q : ℝ → ℝ → ℝ → Prop)
    (h : ∀ (Z Y a : ℕ → ℝ) (a₀ : ℝ), a₀ ∈ K → Tendsto Z atTop atTop →
      (∀ᶠ t in atTop, 0 < Y t) → Tendsto (fun t => s (Y t) (Z t)) atTop (𝓝 2) →
      Tendsto a atTop (𝓝 a₀) → ∀ᶠ t in atTop, Q (Z t) (Y t) (a t)) :
    ∃ δ z₀ : ℝ, 0 < δ ∧ 1 < z₀ ∧ ∀ z : ℝ, z₀ ≤ z → ∀ y : ℝ, 0 < y →
      |s y z - 2| < δ → ∀ a ∈ K, Q z y a := by
  by_contra! hn
  have bad (n : ℕ) := hn ((n:ℝ)+1)⁻¹ ((n:ℝ)+2) (by positivity) (by linarith [(Nat.cast_nonneg (α:=ℝ) n)])
  choose Z hz Y hY hs a ha hb using bad
  have hZ : Tendsto Z atTop atTop :=
    tendsto_atTop_mono (fun n => (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans (hz n))
      tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hS : Tendsto (fun n => s (Y n) (Z n)) atTop (𝓝 2) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [ht.eventually_lt_const hε] with n hε'
    rw [Real.dist_eq]
    exact (hs n).trans hε'
  obtain ⟨b,hbK,φ,hφ,hlim⟩ := hK.tendsto_subseq ha
  obtain ⟨n,hgood⟩ := (h (Z ∘ φ) (Y ∘ φ) (a ∘ φ) b hbK (hZ.comp hφ.tendsto_atTop)
    (Eventually.of_forall (fun n => hY (φ n))) (hS.comp hφ.tendsto_atTop) hlim).exists
  exact hb (φ n) hgood

/-- 分界系数取最大值，同一门槛允许全部正实数长度。 -/
theorem theorem199_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ δ z₀ : ℝ, 0 < δ ∧ 1 < z₀ ∧ ∀ z : ℝ, z₀ ≤ z → ∀ y : ℝ, 0 < y →
    |s y z - 2| < δ → ∀ A : ℕ → ℤ,
      Paper.V z * Paper.f₀ (s y z) + (Paper.Kmax-ε)*log (log z)/(log z)^2 ≤ (N y z A:ℝ)/y ∧
      (N y z A:ℝ)/y ≤ Paper.V z * Paper.F (s y z) - (Paper.Kmax-ε)*log (log z)/(2*(log z)^2) := by
  obtain ⟨δ,z₀,hδ,hz₀,h⟩ := uniform_compact (isCompact_singleton (x := (0:ℝ)))
    (fun z y _ => ∀ A : ℕ → ℤ,
      Paper.V z * Paper.f₀ (s y z) + (Paper.Kmax-ε)*log (log z)/(log z)^2 ≤ (N y z A:ℝ)/y ∧
      (N y z A:ℝ)/y ≤ Paper.V z * Paper.F (s y z) - (Paper.Kmax-ε)*log (log z)/(2*(log z)^2))
    (fun _ _ _ _ _ hz hp hy _ => theorem199 hz hp hy ε hε)
  exact ⟨δ,z₀,hδ,hz₀,fun z hz y hp hy => h z hz y hp hy 0 rfl⟩

def comparison (u ε z y a : ℝ) (up : Bool) : Prop :=
  |(Paper.B z)^2 * error u up a y z| < ε ∧
    ∀ A : ℕ → ℤ, Paper.gap u up a - ε < signedDifference u up a y z A

theorem comparison_eventually {u ε : ℝ} (hu : 2 ≤ u) (hu' : u < 3) (hε : 0 < ε)
    {ι : Type*} {l : Filter ι} {Z Y a : ι → ℝ} {a₀ : ℝ} (up : Bool)
    (hz : Tendsto Z l atTop) (hp : ∀ᶠ t in l, 0 < Y t)
    (hy : Tendsto (fun t => s (Y t) (Z t)) l (𝓝 2)) (ha : Tendsto a l (𝓝 a₀)) :
    ∀ᶠ t in l, comparison u ε (Z t) (Y t) (a t) up := by
  have hg : Tendsto (fun t => Paper.gap u up (a t)) l (𝓝 (Paper.gap u up a₀)) :=
    (ha.const_add (Paper.Kmax - Paper.K u)).const_mul _
  have he := expansion hu hu' up hz (ratio_limit u hz hy ha)
  let b := Paper.gap u up a₀ - ε/2
  have hb : b < Paper.gap u up a₀ := by dsimp [b]; linarith
  have hb' : Paper.gap u up a₀ < b + ε := by dsimp [b]; linarith
  filter_upwards [hg.eventually_lt_const hb',remainder hu hu' up hz hp hy ha hb,
    (Metric.tendsto_nhds.mp he) ε hε] with t ht hr hc
  rw [Real.dist_eq,sub_zero] at hc
  exact ⟨hc,fun A => lt_trans (by linarith only [ht]) (hr A)⟩

/-- 引理 200 两行的统一加强。分界 u 固定，a 可在任意给定紧集内变化。 -/
theorem lemma200_uniform {u ε : ℝ} (hu : 2 ≤ u) (hu' : u < 3) (hε : 0 < ε)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ δ z₀ : ℝ, 0 < δ ∧ 1 < z₀ ∧ ∀ z : ℝ, z₀ ≤ z → ∀ y : ℝ, 0 < y →
      |s y z - 2| < δ → ∀ a ∈ K, ∀ up : Bool,
        |(Paper.B z)^2 * error u up a y z| < ε ∧
        ∀ A : ℕ → ℤ, Paper.gap u up a - ε < signedDifference u up a y z A := by
  apply uniform_compact hK (fun z y a => ∀ up, comparison u ε z y a up)
  intro Z Y a a₀ _ hz hp hy ha
  filter_upwards [comparison_eventually hu hu' hε false hz hp hy ha,
    comparison_eventually hu hu' hε true hz hp hy ha] with t hl hu
  rintro (_|_)
  · exact hl
  · exact hu

/-- 原稿的整段参数范围连同端点 0 可共用一个门槛。 -/
theorem lemma200_interval {u ε : ℝ} (hu : 2 ≤ u) (hu' : u < 3) (hε : 0 < ε) :
    ∃ δ z₀ : ℝ, 0 < δ ∧ 1 < z₀ ∧ ∀ z : ℝ, z₀ ≤ z → ∀ y : ℝ, 0 < y →
      |s y z - 2| < δ → ∀ a : ℝ, 0 ≤ a → a ≤ 1/100 → ∀ up : Bool,
        |(Paper.B z)^2 * error u up a y z| < ε ∧
        ∀ A : ℕ → ℤ, -ε < signedDifference u up a y z A := by
  obtain ⟨δ,z₀,hδ,hz₀,h⟩ := lemma200_uniform hu hu' hε
    (isCompact_Icc (a := (0:ℝ)) (b := 1/100))
  obtain ⟨_,_,_,_,hm,_⟩ := Paper.Kmax_attained
  refine ⟨δ,z₀,hδ,hz₀,?_⟩
  intro z hz y hp hy a ha ha' up
  obtain ⟨hl,hr⟩ := h z hz y hp hy a ⟨ha,ha'⟩ up
  have hg : 0 ≤ Paper.gap u up a := by
    rw [Paper.gap_eq,← Paper.K_eq]
    exact mul_nonneg (mul_pos (exp_pos _) (Sieve.d_pos _)).le
      (add_nonneg (sub_nonneg.mpr (hm u hu hu'.le)) ha)
  exact ⟨hl,fun A => lt_of_le_of_lt (by linarith only [hg]) (hr A)⟩

/-- 与独立的整数长度定义直接核对。 -/
theorem nat_inputs (u : ℝ) (up : Bool) (a : ℝ) (y : ℕ) (z : ℝ) (A : ℕ → ℤ) :
    N y z A = Paper.N y z A ∧ s y z = Paper.s y z ∧ r u a y z = Paper.r u a y z ∧
    root u up a y z = Paper.root u up a y z ∧ error u up a y z = Paper.error u up a y z ∧
    signedDifference u up a y z A = Paper.signedDifference u up a y z A := by
  have hn : N y z A = Paper.N y z A := by rw [N,Nat.floor_natCast]
  refine ⟨hn,rfl,rfl,rfl,rfl,?_⟩
  rw [signedDifference,hn]
  rfl

theorem positive_length {y : ℕ} {z : ℝ} (h : |Paper.s y z - 2| < 1) : 0 < (y:ℝ) := by
  by_contra! hn
  have hy := le_antisymm hn (Nat.cast_nonneg _)
  norm_num [Paper.s,hy] at h

/-- 将统一实数版本直接还原为只依赖 Mathlib 的定理 199 陈述。 -/
theorem recover_theorem199 : Paper.Theorem199 := by
  intro u hu hu' ε hε
  obtain ⟨_,_,_,_,hm,_⟩ := Paper.Kmax_attained
  obtain ⟨δ,z₀,hδ,hz₀,h⟩ := theorem199_uniform hε
  refine ⟨min δ 1,max z₀ (exp 1),lt_min hδ zero_lt_one,hz₀.trans_le (le_max_left _ _),?_⟩
  intro z hz y hy A
  obtain ⟨hz',he⟩ := max_le_iff.mp hz
  obtain ⟨hy',hy₁⟩ := lt_min_iff.mp hy
  obtain ⟨hl,hr⟩ := h z hz' y (positive_length hy₁) hy' A
  have hn := (nat_inputs u false 0 y z A).1
  have hs : s y z = Paper.s y z := rfl
  rw [hn,hs] at hl hr
  have ht : 0 ≤ log (log z) := log_nonneg (by simpa using log_le_log (exp_pos 1) he)
  have hc := mul_le_mul_of_nonneg_right (sub_le_sub (hm u hu hu'.le) (le_refl ε) :
    Paper.K u - ε ≤ Paper.Kmax - ε) ht
  exact ⟨le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right hc (sq_nonneg _))) hl,
    hr.trans (sub_le_sub le_rfl (div_le_div_of_nonneg_right hc (by positivity)))⟩

/-- 将移动参数结果还原为原式的两行，包括对余数取下确界。 -/
theorem recover_lemma200 : Paper.Lemma200 := by
  intro u hu hu' up a ha _ Z Y hz hy
  have hp : ∀ᶠ t in atTop, 0 < (Y t:ℝ) := by
    filter_upwards [(Metric.tendsto_nhds.mp hy) 1 zero_lt_one] with t ht
    exact positive_length (by rwa [Real.dist_eq] at ht)
  have ht := lemma200 hu hu' up hz hp hy (tendsto_const_nhds (x := a))
  refine ⟨ht.1,?_⟩
  have hl := (EReal.coe_nonneg.mpr (Paper.gap_pos hu hu' up ha).le).trans ht.2
  simpa only [signedDifference,N,Nat.floor_natCast,root,Paper.root,r,Paper.r] using hl

end
end JacobsthalResearch.Moving
