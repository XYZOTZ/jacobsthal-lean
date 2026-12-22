import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

/-! §170, (1883) and §173.2. Exactly which coefficients admit
a strict sampling margin, together with a fixed explicit δ witness. -/
namespace JacobsthalQueue

theorem admissible_coefficient_iff {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    (∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ μ*lam < δ-δ^2/2) ↔ lam < 1/(2*μ) := by
  have h2 : 0 < 2*μ := by linarith
  constructor
  · rintro ⟨δ,_,_,h⟩
    apply (lt_div_iff₀ h2).mpr
    nlinarith [sq_nonneg (1-δ)]
  · intro h
    have hlim := (lt_div_iff₀ h2).mp h
    let δ := (1/2:ℝ)+μ*lam
    have hδ : 0 < δ := by dsimp [δ]; nlinarith [mul_pos hμ hlam]
    have hu : δ < 1 := by dsimp [δ]; linarith
    refine ⟨δ,hδ,hu,?_⟩
    have he : μ*lam=δ-1/2 := by dsimp [δ]; ring
    rw [he]
    nlinarith [mul_pos (sub_pos.mpr hu) (show 0 < 1+δ by linarith)]

theorem simultaneous_slack {δ μ lam : ℝ} (hδ : 0 < δ) (h : μ*lam < δ-δ^2/2) :
    ∃ ε : ℝ, 0 < ε ∧ 2*ε < δ ∧ μ*lam+5*ε < δ-δ^2/2 := by
  let ε := min (δ/4) ((δ-δ^2/2-μ*lam)/10)
  have hp : 0 < ε := lt_min (by linarith) (by linarith)
  refine ⟨ε,hp,?_,?_⟩
  · linarith [show ε ≤ δ/4 from min_le_left ..]
  · linarith [show ε ≤ (δ-δ^2/2-μ*lam)/10 from min_le_right ..]

end JacobsthalQueue