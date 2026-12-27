import Mathlib

open Finset
namespace JacobsthalQueue.SignedPrimeSieve177
noncomputable section
open scoped Classical
set_option autoImplicit false

/-- The actual finite prime population in the left-open right-closed interval,
restricted to the permitted classes mod Q (q=1 allowed). -/
def primesIn (X H Q:ℕ) (A:Finset ℕ) : Finset ℕ :=
  ((Ioc (X-H) X).filter (fun p=>p.Prime∧p%Q∈A))

/-- The product of all active forbidden prime hits for this p. -/
def hitProduct (E:Finset ℕ) (a:ℕ→ℕ) (p:ℕ) : ℕ :=
  ∏ t∈E.filter (fun t=>p%t=a t%t),t

def clean (E:Finset ℕ) (a:ℕ→ℕ) (p:ℕ) : Prop :=
  ∀t∈E,p%t≠a t%t

def weightedHit (P:Finset ℕ) (E:Finset ℕ) (a:ℕ→ℕ) (d:ℕ) : ℝ :=
  ∑p∈P.filter (fun p=>d∣hitProduct E a p),Real.log (p:ℝ)

def weightedClean (P:Finset ℕ) (E:Finset ℕ) (a:ℕ→ℕ) : ℝ :=
  ∑p∈P.filter (clean E a),Real.log (p:ℝ)

theorem hitProduct_eq_one_iff (E:Finset ℕ) (a:ℕ→ℕ) (he:∀t∈E,t.Prime) (p:ℕ) :
    hitProduct E a p=1 ↔ clean E a p := by
  classical
  constructor
  · intro h t ht hcong
    have hm:t∈E.filter (fun t=>p%t=a t%t):=mem_filter.mpr ⟨ht,hcong⟩
    have hd:t∣hitProduct E a p := dvd_prod_of_mem _ hm
    rw [h] at hd
    exact (he t ht).not_dvd_one hd
  · intro h
    have he' : E.filter (fun t=>p%t=a t%t)=∅ := by
      apply filter_eq_empty_iff.mpr
      intro x hx
      exact h x hx
    simp [hitProduct,he']

/-- Exact finite divisor-hit expansion: one never assumes equidistribution
of any prime class to derive this identity. -/
theorem weighted_expand (P E D:Finset ℕ) (a:ℕ→ℕ) (lam:ℕ→ℝ) :
    ∑d∈D,lam d*weightedHit P E a d =
      ∑p∈P,(Real.log (p:ℝ))*(∑d∈D.filter (fun d=>d∣hitProduct E a p),lam d) := by
  simp only [weightedHit,sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro d hd
  split_ifs <;> ring

/-- A genuine pointwise lower-sieve witness suffices for the log-weighted
lower count on actual prime points. No AP theorem is hidden in this step. -/
theorem weighted_minorant (P E D:Finset ℕ) (a:ℕ→ℕ) (lam:ℕ→ℝ)
    (hP:∀p∈P,p.Prime)
    (hminor:∀p∈P, (∑d∈D.filter (fun d=>d∣hitProduct E a p),lam d) ≤
      if clean E a p then 1 else 0) :
    ∑d∈D,lam d*weightedHit P E a d ≤ weightedClean P E a := by
  rw [weighted_expand,weightedClean,sum_filter]
  apply sum_le_sum
  intro p hp
  have hlog : 0≤Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le)
  have hm := mul_le_mul_of_nonneg_left (hminor p hp) hlog
  split_ifs at hm ⊢ <;> simpa using hm

/-- Instead of moduli-uniform AP estimates, the lower sieve uses only its
signed aggregate discrepancy. Arbitrarily large errors of individual
progressions are permitted as long as the actual signed sum is adequate. -/
theorem signed_error_transfer (P E D:Finset ℕ) (a:ℕ→ℕ) (lam main:ℕ→ℝ) (M err:ℝ)
    (hP:∀p∈P,p.Prime)
    (hminor:∀p∈P, (∑d∈D.filter (fun d=>d∣hitProduct E a p),lam d) ≤
      if clean E a p then 1 else 0)
    (hmain:M≤∑d∈D,lam d*main d)
    (hsigned: -err≤∑d∈D,lam d*(weightedHit P E a d-main d)) :
    M-err≤weightedClean P E a := by
  have h:=weighted_minorant P E D a lam hP hminor
  simp only [mul_sub,sum_sub_distrib] at hsigned
  linarith

theorem unweight_upper (P E:Finset ℕ) (a:ℕ→ℕ) (X:ℕ)
    (hP:∀p∈P,p.Prime∧p≤X) :
    weightedClean P E a ≤ ((P.filter (clean E a)).card:ℝ)*Real.log (X:ℝ) := by
  unfold weightedClean
  calc
    _ ≤ ∑_p∈P.filter (clean E a),Real.log (X:ℝ) := by
      apply sum_le_sum
      intro p hp
      have hh := hP p (mem_filter.mp hp).1
      exact Real.log_le_log (by exact_mod_cast hh.1.pos) (by exact_mod_cast hh.2)
    _ = _ := by simp

/-- Actual Eq(1963) replacement interface in the subinterval. The required
signed estimate is on the true weighted prime population for the permitted
Q classes, plus actual divisor congruence hits, not an abstract count. -/
theorem actual_count (X H Q:ℕ) (A E D:Finset ℕ) (a:ℕ→ℕ) (lam main:ℕ→ℝ) (M err:ℝ)
    (hX:1<X)
    (hminor:∀p∈primesIn X H Q A, (∑d∈D.filter (fun d=>d∣hitProduct E a p),lam d) ≤
      if clean E a p then 1 else 0)
    (hmain:M≤∑d∈D,lam d*main d)
    (hsigned: -err≤∑d∈D,lam d*(weightedHit (primesIn X H Q A) E a d-main d)) :
    (M-err)/Real.log (X:ℝ) ≤ (((primesIn X H Q A).filter (clean E a)).card:ℝ) := by
  have hp (p:ℕ) (h:p∈primesIn X H Q A):p.Prime∧p≤X :=
    ⟨(mem_filter.mp h).2.1,(mem_Ioc.mp (mem_filter.mp h).1).2⟩
  apply (div_le_iff₀ (Real.log_pos (by exact_mod_cast hX))).mpr
  exact (signed_error_transfer _ E D a lam main M err (fun p h=>(hp p h).1) hminor hmain hsigned).trans
    (unweight_upper _ E a X hp)

end
end JacobsthalQueue.SignedPrimeSieve177
