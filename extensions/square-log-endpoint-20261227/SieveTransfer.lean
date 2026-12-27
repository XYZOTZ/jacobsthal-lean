import CriticalScales
import FiniteSurvivor
import Mathlib.Tactic.FieldSimp

open Filter Real
namespace JacobsthalQueue
noncomputable section

def cutoff (k : ℕ) : ℝ := (k:ℝ) * log k
def trialLen (d : ℝ) (k : ℕ) : ℕ := ⌊squareScale d (cutoff k)⌋₊

theorem cutoff_grows : Tendsto cutoff atTop atTop := by
  have ht : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ ht
  filter_upwards [ht.eventually_ge_atTop 0,(tendsto_log_atTop.comp ht).eventually_ge_atTop 1]
    with k hk hl
  exact le_mul_of_one_le_right hk hl

/-- The floor in the definition of the comparison interval is eventually nonzero. -/
theorem trialLen_pos {d : ℝ} (hd : 0 < d) :
    ∀ᶠ k : ℕ in atTop, 0 < trialLen d k := by
  have hs := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (zero_lt_one : (0:ℝ)<1)).bound (inv_pos.mpr hd)
  filter_upwards [cutoff_grows.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp cutoff_grows).eventually_ge_atTop 1,
    (tendsto_log_atTop.comp cutoff_grows).eventually hs] with k hz hl h
  let z := cutoff k
  change 1 ≤ z at hz
  change 1 ≤ log z at hl
  change ‖(log (log z))^(2:ℝ)‖ ≤ d⁻¹ * ‖(log z)^(1:ℝ)‖ at h
  rw [Real.rpow_two,Real.rpow_one,Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (by linarith)] at h
  have h' := mul_le_mul_of_nonneg_left h hd.le
  rw [← mul_assoc,mul_inv_cancel₀ hd.ne',one_mul] at h'
  have hh := exp_le_exp.mpr (neg_le_neg h')
  rw [exp_neg,exp_log (by linarith)] at hh
  apply Nat.floor_pos.mpr
  calc
    (1:ℝ) ≤ z := hz
    _ = z^2*z⁻¹ := by
      have hzne : z ≠ 0 := by linarith
      field_simp
    _ ≤ squareScale d z := by
      unfold squareScale
      rw [neg_mul]
      exact mul_le_mul_of_nonneg_left hh (sq_nonneg z)

/-- Algebraic separation of total large-prime deletion and sieve survivors.
The deletion constant A may be arbitrary; b>0 is any fixed surplus. -/
theorem deletion_separation (A : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ k : ℕ in atTop, ∀ Y : ℝ, 0 < Y →
      (k:ℝ) * (A*Y/(cutoff k*log (cutoff k))) <
        b*Y*(log (log (cutoff k)))^2/(log (cutoff k))^2 := by
  have ht : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hv := tendsto_log_atTop.comp (tendsto_log_atTop.comp cutoff_grows)
  filter_upwards [ht.eventually_gt_atTop 1, cutoff_grows.eventually_gt_atTop 1,
    hv.eventually_ge_atTop 1, hv.eventually_gt_atTop ((2*max A 0)/b)] with k hk hz h1 h2
  intro Y hY
  let z := cutoff k
  let v := log (log z)
  change (1:ℝ) ≤ v at h1
  change 2*max A 0/b < v at h2
  change 1 < z at hz
  have hk₀ := zero_lt_one.trans hk
  have hL := log_pos hk
  have hz₀ := zero_lt_one.trans hz
  have hlog := log_pos hz
  have hlogk : log z ≤ 2*log (k:ℝ) := by
    change log ((k:ℝ)*log k) ≤ _
    rw [log_mul hk₀.ne' hL.ne']
    linarith [log_le_sub_one_of_pos hL]
  have h₂ := (div_lt_iff₀ hb).mp h2
  have h₂' : 2*max A 0 < b*v^2 := by
    have hs : v ≤ v^2 := by nlinarith [mul_nonneg (show 0 ≤ v by linarith) (sub_nonneg.mpr h1)]
    nlinarith [mul_le_mul_of_nonneg_left hs hb.le]
  have hleft : A * log z < b*v^2 * log (k:ℝ) :=
    calc
      A * log z ≤ max A 0 * log z := mul_le_mul_of_nonneg_right (le_max_left ..) hlog.le
      _ ≤ max A 0 * (2*log (k:ℝ)) := mul_le_mul_of_nonneg_left hlogk (le_max_right ..)
      _ = (2*max A 0) * log (k:ℝ) := by ring
      _ < _ := mul_lt_mul_of_pos_right h₂' hL
  change (k:ℝ) * (A*Y/(z*log z)) < b*Y*v^2/(log z)^2
  rw [← mul_div_assoc]
  apply (div_lt_div_iff₀ (mul_pos hz₀ hlog) (sq_pos_of_pos hlog)).mpr
  have hh := mul_lt_mul_of_pos_right hleft (mul_pos (mul_pos hk₀ hY) hlog)
  dsimp only [z,cutoff] at *
  nlinarith only [hh]

/-- Independent finite-data contract: what the analytic sieve proof still has
to establish at a critical interval. No statement about full coprimality or h
is included in the contract. Only individual large-prime rows are bounded. -/
def SampleRows (d b A : ℝ) (k n : ℕ) (a : ℤ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ Finset.range (trialLen d k) ∧
    (∀ i ∈ S, ∀ p ∈ n.primeFactors, p ≤ ⌊cutoff k⌋₊ → ¬p ∣ (a+(i:ℤ)).natAbs) ∧
    b*(trialLen d k:ℝ)*(log (log (cutoff k)))^2/(log (cutoff k))^2 ≤ S.card ∧
    ∀ p ∈ largeRows n ⌊cutoff k⌋₊,
      ((divisibleRows S a p).card : ℝ) ≤ A*(trialLen d k:ℝ)/(cutoff k*log (cutoff k))

/-- The signed-interval form of (1882) follows from the critical-scale small
prime survival and per-large-prime deletion estimates. These analytic inputs
are explicit arguments, not fabricated constants or axioms. -/
theorem square_interval_of_rows {c d b A : ℝ} (hc : 0<c) (hcd : c<d)
    (hb : 0<b) (hA : 0 ≤ A)
    (input : ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 0<n → n.primeFactors.card ≤ k →
      ∀ a : ℤ, SampleRows d b A k n a) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 0<n → n.primeFactors.card ≤ k →
      ∀ a : ℤ, ∃ i : ℕ, i < ⌊squareScale c k⌋₊ ∧ (a+(i:ℤ)).natAbs.Coprime n := by
  have ht : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [input, trialLen_pos (hc.trans hcd), deletion_separation A hb,
      cutoff_absorption hc hcd, ht.eventually_gt_atTop 0,
      (tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
      cutoff_grows.eventually_gt_atTop 1] with k hi hY hsep hscale hk hL hz
  intro n hn hk' a
  obtain ⟨S,hsub,hs,hnum,hp⟩ := hi n hn hk' a
  let z := cutoff k
  let Y := trialLen d k
  let B : ℝ := A*(Y:ℝ)/(z*log z)
  let P := largeRows n ⌊z⌋₊
  have hZ : 0<z := zero_lt_one.trans hz
  have hlog : 0 < log z := log_pos hz
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpc : P.card ≤ k := (Finset.card_le_card (Finset.filter_subset _ _)).trans hk'
  have hrows :
      ((∑ p ∈ P,(divisibleRows S a p).card : ℕ) : ℝ) ≤ (k:ℝ)*B := by
    push_cast
    calc
      _ ≤ ∑ _p ∈ P, B := Finset.sum_le_sum hp
      _ = (P.card:ℝ)*B := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hpc) hB
  have hless := (hrows.trans_lt (hsep Y (Nat.cast_pos.mpr hY))).trans_le hnum
  obtain ⟨i,hiy,hcop⟩ := survivor_to_coprime hn a hsub hs (by exact_mod_cast hless)
  have hcut : (k:ℝ) ≤ cutoff k := le_mul_of_one_le_right hk.le hL
  exact ⟨i,hiy.trans_le (Nat.le_floor (hscale z hcut le_rfl)),hcop⟩
/-- Verbatim mathematical definitions of j(n) and h(k) in the existing
JacobsthalResearch.Semantics.lean. This light endpoint does not import the old
sieve proof. The constructor n=1 witnesses nonemptiness, including k=0. -/
def j970 (n : ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ ∀ a : ℤ,
  ∃ i : ℕ, i<m ∧ (a+i).natAbs.Coprime n}
def h970 (k : ℕ) : ℕ := sSup {r : ℕ | ∃ n : ℕ, 0<n ∧
  n.primeFactors.card≤k ∧ j970 n=r}

theorem h970_of_interval {k m : ℕ} (hm : 0<m)
    (hx : ∀ n : ℕ, 0<n → n.primeFactors.card≤k → ∀ a : ℤ,
      ∃ i : ℕ, i<m ∧ (a+i).natAbs.Coprime n) : h970 k ≤ m := by
  apply csSup_le
  · exact ⟨j970 1,1,by decide,by simp,rfl⟩
  · rintro _ ⟨n,hn,hp,rfl⟩
    exact csInf_le (OrderBot.bddBelow _) ⟨hm,hx n hn hp⟩

/-- Strong manuscript headline, *conditional* on uniform critical-scale
survival and per-prime deletion; no hidden premise about h(k). -/
theorem h970_square_of_rows {c d b A : ℝ} (hc : 0<c) (hcd : c<d)
    (hb : 0<b) (hA : 0 ≤ A)
    (input : ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 0<n → n.primeFactors.card ≤ k →
      ∀ a : ℤ, SampleRows d b A k n a) :
    ∀ᶠ k : ℕ in atTop, (h970 k:ℝ) ≤ squareScale c k := by
  filter_upwards [square_interval_of_rows hc hcd hb hA input] with k hk
  obtain ⟨i,hi,_⟩ := hk 1 (by decide) (by simp) 0
  exact (Nat.cast_le.mpr (h970_of_interval ((Nat.zero_le i).trans_lt hi) hk)).trans
    (Nat.floor_le (by unfold squareScale; positivity))
end
end JacobsthalQueue