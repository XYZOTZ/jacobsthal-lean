import JacobsthalResearch.GeneralResults
import JacobsthalResearch.IntervalFinite
import JacobsthalResearch.IntervalScale

open Filter Real OAI.Erdos970 NumberTheoryLean
open scoped Topology

namespace JacobsthalResearch.Interval
noncomputable section

theorem sqrt_ratio {H : ℕ} (hH : 1 < H) : Sieve.s H √(H:ℝ) = 2 := by
  have h := log_pos (show (1:ℝ) < H by exact_mod_cast hH)
  rw [Sieve.s, log_sqrt (by positivity)]
  field_simp

theorem sqrt_sieve {K u : ℝ} (hu : 2 ≤ u) (hu' : u < 3) (hK : K < coefficient u) :
    ∀ᶠ H : ℕ in atTop, ∀ A : ℕ → ℕ,
      (Sieve.N H √(H:ℝ) A : ℝ) / H ≤
        Sieve.V √(H:ℝ) * exp eulerMascheroniConstant - K * Sieve.rate √(H:ℝ) / 2 := by
  have hz : Tendsto (fun H : ℕ => √(H:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hy : Tendsto (fun H : ℕ => Sieve.s H √(H:ℝ)) atTop (𝓝 2) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (1:ℕ)] with H hH using (sqrt_ratio hH).symm
  filter_upwards [Sieve.theorem199 hu hu' (Y := id) hz hy _ (sub_pos.mpr hK),
    eventually_gt_atTop (1:ℕ)] with H hh hH
  intro A
  have hi := (hh A).2
  have he : LinearSieveFunctions.F BuchstabBridge.sieveA 2 = exp eulerMascheroniConstant := by
    change Sieve.model .odd 2 = _
    rw [Sieve.model_odd (by norm_num) (by norm_num)]
    ring
  simpa only [id_eq, sqrt_ratio hH, he, sub_sub_cancel] using hi

/-- 公式 (1623) 对每个正的 C < K 成立。 -/
theorem interval_upper {C u : ℝ} (hu : 2 ≤ u) (hu' : u < 3) (hC : 0 ≤ C)
    (hK : C < coefficient u) :
    ∀ᶠ H : ℕ in atTop, ∀ (b : ℤ) (S : Finset ℤ),
      InBlock S b H → Sparse S → (S.card:ℝ) ≤ bound C H := by
  obtain ⟨K,hk,hk'⟩ := exists_between hK
  have hz : Tendsto (fun H : ℕ => √(H:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [sqrt_sieve hu hu' hk', hz.eventually (absorb_upper hC hk),
    eventually_gt_atTop (0:ℕ)] with H hn ha hH
  intro b S h hs
  have hp : 0 < (H:ℝ) := by exact_mod_cast hH
  have he : (√(H:ℝ))^2 = H := sq_sqrt hp.le
  rw [he] at ha
  obtain ⟨A,hA⟩ := sparse_sieve h hs (sqrt_nonneg (H:ℝ))
  have hb := (add_le_add_left (hn A) (1 / √(H:ℝ))).trans ha
  have hroot : (1 / √(H:ℝ)) * H = √(H:ℝ) := by field_simp; exact he.symm
  have hh := mul_le_mul_of_nonneg_right hb hp.le
  rw [add_mul, div_mul_cancel₀ _ hp.ne', hroot, div_mul_eq_mul_div] at hh
  exact hA.trans hh

theorem interval_217535 :
    ∀ᶠ H : ℕ in atTop, ∀ (b : ℤ) (S : Finset ℤ), InBlock S b H →
      (∀ p : ℕ, p.Prime → ∃ a : ℤ, (S.filter (fun n => Int.ModEq (p:ℤ) n a)).card ≤ 1) →
        (S.card:ℝ) ≤ 2 * H / (log (H:ℝ) + 43507 / 20000 * log (log (H:ℝ))) :=
  interval_upper (u := 2219/1000) (C := 43507/20000) (by norm_num) (by norm_num)
    (by norm_num) (by linarith [fixed_margin])

end
end JacobsthalResearch.Interval
