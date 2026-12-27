import Mathlib

open Finset Filter
open scoped BigOperators Topology
namespace DotJac20261227.SieveScale177

/-- The increasing sieve order k≈(log w)^2 is absorbed by any fixed positive
power. This explicitly supplies the scale enlargement absent in a fixed-order CRT. -/
theorem log_sq_add_two_eventually {η : ℝ} (hη : 0<η) :
    ∀ᶠ w : ℝ in atTop, (Real.log w)^2+2≤w^η := by
  let a : ℝ := η/4
  have ha : 0<a := by dsimp [a]; positivity
  have ht := (tendsto_rpow_atTop ha).eventually_ge_atTop (max (2/a) 2)
  filter_upwards [eventually_ge_atTop (1:ℝ),ht] with w hw ht
  have hw0 : 0<w := by linarith
  have hp := Real.rpow_pos_of_pos hw0 a
  have hlog := Real.log_le_sub_one_of_pos hp
  rw [Real.log_rpow hw0] at hlog
  have hlog0 := Real.log_nonneg hw
  have hbound : Real.log w ≤ w^a/a := (le_div_iff₀ ha).mpr (by nlinarith only [hlog])
  have ht1 : 2/a≤w^a := (le_max_left _ _).trans ht
  have ht2 : 2≤w^a := (le_max_right _ _).trans ht
  have hdiv : w^a/a≤(w^a)^2/2 := by
    apply (div_le_iff₀ ha).mpr ?_
    have hm := (div_le_iff₀ ha).mp ht1
    nlinarith only [mul_le_mul_of_nonneg_right hm hp.le]
  have hsq : (Real.log w)^2≤((w^a)^2/2)^2 := by gcongr; exact hbound.trans hdiv
  have hpow : w^η=(w^a)^4 := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hw0.le]
    congr 1
    dsimp [a]
    ring
  rw [hpow]
  nlinarith only [hsq,show 4≤(w^a)^2 by nlinarith only [sq_nonneg (w^a-2),ht2],sq_nonneg ((w^a)^2-4)]

/-- Uniform log of the actual degree-bounded CRT modulus, including width.
All quantities are exposed before the asymptotic step. -/
theorem log_crt_ratio_le {Q : ℕ} {D : Finset ℕ} {P X h : ℝ}
    (hQ : 0<Q) (hD : ∀ t∈D,0<t) (_hP : 0<P) (hDP : ∀ t∈D,(t:ℝ)≤P)
    (hX : 0<X) (hh : 0<h) :
    Real.log (((Q*(∏ t∈D,t):ℕ):ℝ)*X/h) ≤
      Real.log (Q:ℝ)+(D.card:ℝ)*Real.log P+Real.log (X/h) := by
  have hQ' : 0<(Q:ℝ) := by exact_mod_cast hQ
  have hD' : ∀ t∈D,0<(t:ℝ) := fun t ht ↦ by exact_mod_cast hD t ht
  have hp : 0<∏ t∈D,(t:ℝ) := Finset.prod_pos hD'
  have he : (Q:ℝ)*(∏ t∈D,(t:ℝ))*X/h = (Q:ℝ)*((∏ t∈D,(t:ℝ))*(X/h)) := by ring
  rw [Nat.cast_mul,Nat.cast_prod,he,Real.log_mul hQ'.ne' (by positivity)]
  rw [Real.log_mul hp.ne' (by positivity),Real.log_prod (fun t ht ↦ (hD' t ht).ne')]
  have hs : ∑ t∈D,Real.log (t:ℝ) ≤ (D.card:ℝ)*Real.log P := by
    simpa using Finset.sum_le_sum (fun t ht ↦ Real.log_le_log (hD' t ht) (hDP t ht))
  linarith

/-- With α₂<α₃, the actual enlarged CRT/log-width scale obeys Eq1963 at
midpoint exponent α₂*=(α₂+α₃)/2. Here Q and the reciprocal width have
already been bounded at α₂+η (a consequence of the original δ<α₂).
The number of CRT factors may grow up to (log w)^2+2. -/
theorem growing_crt_scale {α₂ α₃ C : ℝ} (ha : α₂<α₃) (hC : 0<C) :
    ∀ᶠ w : ℝ in atTop, ∀ (Q : ℕ) (D : Finset ℕ) (P X h : ℝ),
      0<Q → (∀ t∈D,0<t) → 1≤P → (∀ t∈D,(t:ℝ)≤P) →
      0<X → 0<h → (D.card:ℝ)≤(Real.log w)^2+2 →
      Real.log P≤Real.log w*w^(α₂+(α₃-α₂)/4) →
      Real.log (Q:ℝ)+Real.log (X/h)≤C*Real.log w*w^(α₂+(α₃-α₂)/4) →
      Real.log (((Q*(∏ t∈D,t):ℕ):ℝ)*X/h)≤
        (C+1)*Real.log w*w^((α₂+α₃)/2) := by
  let η : ℝ := (α₃-α₂)/4
  have hη : 0<η := by dsimp [η]; linarith
  filter_upwards [eventually_ge_atTop (1:ℝ),log_sq_add_two_eventually hη] with w hw hk
  intro Q D P X h hQ hD hP hDP hX hh hcard hPr hQr
  have hw0 : 0<w := by linarith
  have hwη : 1≤w^η := Real.one_le_rpow hw hη.le
  have hl : 0≤Real.log w := Real.log_nonneg hw
  have hW : 0≤Real.log w*w^(α₂+η) := by positivity
  change Real.log P≤Real.log w*w^(α₂+η) at hPr
  change Real.log (Q:ℝ)+Real.log (X/h)≤C*Real.log w*w^(α₂+η) at hQr
  have he : w^((α₂+α₃)/2)=w^(α₂+η)*w^η := by
    rw [←Real.rpow_add hw0]
    congr 1
    dsimp [η]
    ring
  have h1 : (D.card:ℝ)*Real.log P ≤ w^η*(Real.log w*w^(α₂+η)) := by
    exact mul_le_mul (hcard.trans hk) hPr (Real.log_nonneg hP) (by linarith : 0≤w^η)
  have h2 : C*Real.log w*w^(α₂+η)≤C*Real.log w*w^(α₂+η)*w^η := by
    exact le_mul_of_one_le_right (by positivity) hwη
  have hb := log_crt_ratio_le hQ hD (by linarith : 0<P) hDP hX hh
  rw [he]
  nlinarith only [hb,hQr,h1,h2]

#print axioms log_sq_add_two_eventually
#print axioms log_crt_ratio_le
#print axioms growing_crt_scale
end DotJac20261227.SieveScale177
