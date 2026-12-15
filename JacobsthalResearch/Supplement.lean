import JacobsthalResearch.Results
import JacobsthalResearch.OptimalGate

open Filter Real
open scoped Asymptotics

namespace JacobsthalResearch.Precision
noncomputable section

/-- 在手稿的固定分界族内取一个有理数分界。 -/
theorem refined_power :
    (fun k : ℕ => (h k : ℝ)) =O[atTop] (fun k : ℕ =>
      (k:ℝ)^2 / ((log k)^((17535032556622/100000000000000:ℚ):ℝ) * log (log k)^2)) := by
  have hh := Sieve.h_power (u := 2.21869624) (by norm_num) (by norm_num)
    (by norm_num) K_near_peak.1
  rw [show (2.17535032556622:ℝ)-2 = ((17535032556622/100000000000000:ℚ):ℝ) by norm_num] at hh
  exact hh

theorem refined_intervals :
    ∀ᶠ H : ℕ in atTop, ∀ Q : ℕ, 0 < Q → ∀ (b : ℤ) (S : Finset ℤ),
      Interval.InBlock S b H → (∀ p : ℕ, p.Prime → ¬ p ∣ Q → Interval.SparseAt S p) →
      (Q.totient:ℝ)/Q * S.card ≤ 2*H / (log H + 2.17535032556622 * log (log H)) :=
  Interval.progression_upper (u := 2.21869624) (by norm_num) (by norm_num)
    (by norm_num) K_near_peak.1

theorem refined_coverage :
    ∀ᶠ z : ℝ in atTop, ∀ (a : ℕ → ℤ) (b : ℤ) (H : ℕ),
      Covered z a b H → (H : ℝ) < z^2 / (log z)^(2.17535032556622:ℝ) :=
  Sieve.cover_of_coefficient (u := 2.21869624) (by norm_num) (by norm_num)
    (by norm_num) K_near_peak.1

end
end JacobsthalResearch.Precision
