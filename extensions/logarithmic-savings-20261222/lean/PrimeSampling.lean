import SampleTest
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Filter Real Finset
open scoped Topology
namespace JacobsthalQueue.Sampling
noncomputable section
variable {P : Type*} [Fintype P] [DecidableEq P]
/-- Literal sampling rate (1765). The estimate does not require primality:
only the explicit inclusion probability and the total harmonic mass matter. -/
theorem prime_sample_probability {m : ℕ} (rows : Finset (Fin (m+1)→P))
    (p : P→ℝ) {w η : ℝ} (hw : 0<w) (hl : 1≤log w) (hp : ∀ t,w≤p t) (hη : 0<η) :
    let a := fun t => 1/p t
    let ξ := (log w)^2/w
    let Δ := fun t => p t*ξ
    (∑ o : Pick (m+1) P,if η≤|sample rows a Δ o-total rows a| then law Δ o else 0)
       ≤ (m+1:ℕ)*(ξ*W a)*((W a)^2+ξ*W a)^m/η^2 := by
  dsimp only
  have pos (t : P) : 0<p t := hw.trans_le (hp t)
  have hl2 : 1≤(log w)^2 := by nlinarith [sq_nonneg (log w-1)]
  apply sample_probability rows
  · intro t;exact (one_div_pos.mpr (pos t)).le
  · intro t
    rw [←mul_div_assoc,le_div_iff₀ hw,one_mul]
    exact (hp t).trans (le_mul_of_one_le_right (pos t).le hl2)
  · intro t; rw [←mul_assoc,one_div_mul_cancel (pos t).ne',one_mul]
  · exact hη
end
end JacobsthalQueue.Sampling
