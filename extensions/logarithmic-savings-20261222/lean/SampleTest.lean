import SampleVariance
open Finset
namespace JacobsthalQueue.Sampling
noncomputable section
variable {Ω P : Type*} [Fintype Ω] [Fintype P] [DecidableEq P] {m : ℕ}
theorem Chebyshev_fin (μ f : Ω→ℝ) (hμ : ∀ o,0≤μ o) {x η : ℝ} (hη : 0<η) :
    (∑ o : Ω,if η≤|f o-x| then μ o else 0) ≤ avg μ (fun o => (f o-x)^2)/η^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hη)]
  unfold avg;rw [Finset.sum_mul]
  apply Finset.sum_le_sum;intro o _
  by_cases h : η≤|f o-x|
  · simp only [if_pos h]
    apply mul_le_mul_of_nonneg_left _ (hμ _)
    simpa only [sq_abs] using pow_le_pow_left₀ hη.le h 2
  · simpa only [if_neg h,zero_mul] using mul_nonneg (hμ o) (sq_nonneg (f o-x))

theorem normalized_variance (w Δ : P→ℝ) (hw : ∀ t,0≤w t) (hΔ : ∀ t,1≤Δ t) {ξ : ℝ}
    (hx : ∀ t,w t*Δ t≤ξ) : 0≤V w Δ ∧ V w Δ≤ξ*W w := by
  constructor
  · exact Finset.sum_nonneg fun t _ => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hΔ t))
  · unfold V W;rw [Finset.mul_sum]
    apply Finset.sum_le_sum;intro t _
    have hm := mul_le_mul_of_nonneg_left (hx t) (hw t)
    nlinarith only [hm,sq_nonneg (w t)]

/-- Single-layer inclusion is 1/Δ and the magnitude of the adjusted
weight is w Δ. For primes and the manuscript's Δ this equals
(log w0)^2 / w0 pointwise, independent of the prime. -/
theorem sample_probability {m : ℕ} (rows : Finset (Fin (m+1)→P)) (w Δ : P→ℝ)
    (hw : ∀ t,0≤w t) (hΔ : ∀ t,1≤Δ t) {ξ η : ℝ}
    (hx : ∀ t,w t*Δ t≤ξ) (hη : 0<η) :
    (∑ o : Pick (m+1) P,if η≤|sample rows w Δ o-total rows w| then law Δ o else 0) ≤
       (m+1:ℕ)*(ξ*W w)*((W w)^2+ξ*W w)^m/η^2 := by
  have hv := normalized_variance w Δ hw hΔ hx
  have pos := add_nonneg (sq_nonneg (W w)) hv.1
  have rate := (true_variance_bound rows w Δ hw hΔ).trans (difference_bound (sq_nonneg _) hv.1 m)
  have hξ : 0≤ξ*W w := hv.1.trans hv.2
  have hp := pow_le_pow_left₀ pos (show (W w)^2+V w Δ ≤ (W w)^2+ξ*W w by linarith only [hv.2]) m
  have hmon : (m+1:ℕ)*V w Δ*((W w)^2+V w Δ)^m ≤
      (m+1:ℕ)*(ξ*W w)*((W w)^2+ξ*W w)^m := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hv.2 (by positivity)) hp (pow_nonneg pos m)
    positivity
  exact (Chebyshev_fin _ _ (probability_law Δ hΔ).1 hη).trans
    (div_le_div_of_nonneg_right (rate.trans hmon) (sq_nonneg _))
theorem total_univ (m : ℕ) (w : P→ℝ) : total (Finset.univ : Finset (Fin m→P)) w=(W w)^m :=
  (Fintype.sum_pow w m).symm

theorem one_step_replacement (Y Δ : P→ℝ) (hY : ∀ t,0≤Y t) (hΔ : ∀ t,1≤Δ t)
    {M ξ η C : ℝ} (hM : 0<M) (hη : 0<η) (hξ : 0≤ξ) (hC : 0≤C)
    (hmax : ∀ t,Y t*Δ t≤M*ξ) (hsum : W Y≤C*M) :
    (∑ o : Pick 1 P,if η*M≤|sample Finset.univ Y Δ o-W Y| then law Δ o else 0) ≤
      C*ξ/η^2 := by
  have hh := sample_probability (m:=0) Finset.univ Y Δ hY hΔ hmax (mul_pos hη hM)
  simp only [total_univ,pow_one,Nat.zero_add,Nat.cast_one,one_mul,pow_zero,mul_one] at hh
  apply hh.trans
  rw [div_le_div_iff₀ (sq_pos_of_pos (mul_pos hη hM)) (sq_pos_of_pos hη)]
  nlinarith only [mul_le_mul_of_nonneg_left hsum (show 0≤ M*ξ*η^2 from
    mul_nonneg (mul_nonneg hM.le hξ) (sq_nonneg _))]

end
end JacobsthalQueue.Sampling
