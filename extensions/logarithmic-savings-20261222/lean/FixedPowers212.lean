import JacobsthalResearch.GeneralTransfer

/-! Conditional bridge from the lower half of §157 Theorem 212 to Corollary 214.
All actual sieve arithmetic, OAI deletion and definitions come from the original
4.34.1 baseline. The weaker arbitrary-fixed-power branch does not import any of
the §169–§178 results or any Granville claim. -/
open Filter Real OAI.Erdos970 NumberTheoryLean
open LargePrimeDeletion SurvivorResidueShift
open scoped Asymptotics Topology
namespace JacobsthalResearch.Sieve
noncomputable section

/-- Lower half of (1746), restricted only to test functions with s(Y,z)→2.
The input is uniform in the arbitrary choices of forbidden residues. -/
def Lower212 : Prop := ∀ c : ℝ, 0<c → ∀ Y : ℝ → ℕ, Growth Y →
  ∀ᶠ z : ℝ in atTop, ∀ A : ℕ → ℕ,
    V z*f₀ (s (Y z) z)+c*rate z ≤ (N (Y z) z A:ℝ)/(Y z)

/-- Only one critical length family and the lower half of the sieve are used.
No growth-rate claim uniform across c is needed. -/
theorem all_critical_of_lower212 (hen : Lower212) {c : ℝ} (hc : 0<c) :
    CriticalLower c := by
  refine ⟨1,zero_lt_one,?_⟩
  have hb := hen (c+2) (by linarith) (criticalLength c) (critical_growth hc)
  filter_upwards [hb,
      (critical_benchmark hc).eventually_const_lt (show -c-1 < -c by linarith),
      rate_pos,critical_length_bounds hc,eventually_gt_atTop (1:ℝ)] with z hz hm hr hy hz'
  intro A
  let _ : ArithmeticGate := ⟨2,le_rfl,by norm_num⟩
  have hv := (lt_div_iff₀ hr).mp hm
  have hz0 := zero_lt_one.trans hz'
  have hY := lt_of_lt_of_le (by positivity : 0 < 2*z*√z) hy.1
  have ht := hz (successorResidues A)
  have hd : rate z ≤ (N (criticalLength c z) z (successorResidues A):ℝ) / (criticalLength c z) := by
    nlinarith only [ht,hv]
  have hh := (le_div_iff₀ hY).mp hd
  rw [N,survivors,positive_survivors_card] at hh
  unfold rate at hh
  linarith only [show (1:ℝ) * (criticalLength c z:ℝ) * log (log z) / (log z)^2 =
    log (log z)/(log z)^2 * (criticalLength c z:ℝ) by ring,hh]

/-- For every fixed A>0 the actual original h(k) is bounded by
D k² / [(log k)^A (log log k)^2]. All dependence on A precedes k and n. -/
theorem fixed_power_of_lower212 (hen : Lower212) {a : ℝ} (ha : 0<a) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ k : ℕ in atTop, (h k:ℝ) ≤
        D*(k:ℝ)^2/((log k)^a * log (log k)^2) := by
  have hc : 0<a+2 := by linarith
  obtain ⟨D,hD,hbound⟩ := jacobsthal_of_critical hc (all_critical_of_lower212 hen hc)
  refine ⟨D,hD,?_⟩
  filter_upwards [hbound] with k hk
  obtain ⟨m,hm,hm'⟩ := hk
  rw [show a+2-2=a by ring] at hm'
  exact (Nat.cast_le.mpr ((bound_iff_h_le k m).mp hm)).trans hm'
end
end JacobsthalResearch.Sieve