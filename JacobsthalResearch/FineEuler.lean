import JacobsthalResearch.Coefficient

open Real Filter Set
open scoped Topology

namespace JacobsthalResearch.Precision
noncomputable section

def c₆ (x : ℝ) := correction x + x^6/252
def c₈ (x : ℝ) := c₆ x - x^8/240

def step (c : ℝ → ℝ) (x : ℝ) :=
  x/(1+x) - log (1+x) + c (x/(1+x)) - c x

def corrected (c : ℝ → ℝ) (n : ℕ) := (harmonic n:ℝ) - log n + c (n:ℝ)⁻¹

theorem c₆_deriv {f : ℝ → ℝ} {x d : ℝ} (hf : HasDerivAt f d x) :
    HasDerivAt (fun u => c₆ (f u))
      (-d/2 + 2*f x*d/12 - 4*f x^3*d/120 + 6*f x^5*d/252) x := by
  have hh := (((hf.neg.div_const 2).add ((hf.pow 2).div_const 12)).sub
    ((hf.pow 4).div_const 120)).add ((hf.pow 6).div_const 252)
  norm_num at hh
  exact hh

theorem c₈_deriv {f : ℝ → ℝ} {x d : ℝ} (hf : HasDerivAt f d x) :
    HasDerivAt (fun u => c₈ (f u))
      (-d/2 + 2*f x*d/12 - 4*f x^3*d/120 + 6*f x^5*d/252 - 8*f x^7*d/240) x := by
  have hh := (c₆_deriv hf).sub ((hf.pow 8).div_const 240)
  norm_num at hh
  exact hh

set_option maxHeartbeats 900000 in
theorem step₆_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (step c₆)
      (-(x^8*(63 + 126*x + 98*x^2 + 35*x^3 + 5*x^4)/(210*(1+x)^7))) x := by
  have ht := hasDerivAt_id' x
  have hs := ht.const_add 1
  have hp : 1+x ≠ 0 := by positivity
  have hq := ht.div hs hp
  convert (((hq.sub (hs.log hp)).add (c₆_deriv hq)).sub (c₆_deriv ht)) using 1
  · rfl
  dsimp
  field_simp
  ring

set_option maxHeartbeats 1200000 in
theorem step₈_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (step c₈)
      (x^10*(175 + 525*x + 709*x^2 + 543*x^3 + 247*x^4 + 63*x^5 + 7*x^6)/
        (210*(1+x)^9)) x := by
  have ht := hasDerivAt_id' x
  have hs := ht.const_add 1
  have hp : 1+x ≠ 0 := by positivity
  have hq := ht.div hs hp
  convert (((hq.sub (hs.log hp)).add (c₈_deriv hq)).sub (c₈_deriv ht)) using 1
  · rfl
  dsimp
  field_simp
  ring

theorem step₆_nonpos {x : ℝ} (hx : 0 ≤ x) : step c₆ x ≤ 0 := by
  have hm : AntitoneOn (step c₆) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (0:ℝ))
    · exact fun t ht => (step₆_deriv ht).continuousAt.continuousWithinAt
    · exact fun t ht => (step₆_deriv (interior_subset ht : t ∈ Ici (0:ℝ))).differentiableAt.differentiableWithinAt
    · intro t ht
      have hs : 0 ≤ t := interior_subset ht
      rw [(step₆_deriv hs).deriv]
      exact neg_nonpos.mpr (by positivity)
  simpa [step] using hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx

theorem step₈_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ step c₈ x := by
  have hm : MonotoneOn (step c₈) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
    · exact fun t ht => (step₈_deriv ht).continuousAt.continuousWithinAt
    · exact fun t ht => (step₈_deriv (interior_subset ht : t ∈ Ici (0:ℝ))).differentiableAt.differentiableWithinAt
    · intro t ht
      have hs : 0 ≤ t := interior_subset ht
      rw [(step₈_deriv hs).deriv]
      positivity
  simpa [step] using hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx

theorem difference (c : ℝ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    corrected c (n+1) - corrected c n = step c (n:ℝ)⁻¹ := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 : 1+(n:ℝ)⁻¹ = ((n:ℝ)+1)/n := by field_simp
  have h2 : (n:ℝ)⁻¹ / (1+(n:ℝ)⁻¹) = ((n:ℝ)+1)⁻¹ := by rw [h1]; field_simp
  rw [step,h2,h1,log_div (by positivity) hn0.ne',corrected,corrected,harmonic_succ]
  push_cast
  ring

theorem corrected_limit {c : ℝ → ℝ} (hc : Continuous c) (h0 : c 0 = 0) :
    Tendsto (corrected c) atTop (𝓝 eulerMascheroniConstant) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := tendsto_harmonic_sub_log.add (hc.continuousAt.tendsto.comp ht)
  rw [h0,add_zero] at h
  exact h

/-- 两个相邻阶修正的精确夹逼。 -/
theorem euler_interval {n : ℕ} (hn : 1 ≤ n) :
    corrected c₈ n ≤ eulerMascheroniConstant ∧ eulerMascheroniConstant ≤ corrected c₆ n := by
  constructor
  · apply ge_of_tendsto (corrected_limit (c := c₈)
      (by unfold c₈ c₆ correction; fun_prop) (by norm_num [c₈,c₆,correction]))
    filter_upwards [eventually_ge_atTop n] with m hm
    refine Nat.rel_of_forall_rel_succ_of_le_of_le (· ≤ ·) (f := corrected c₈) ?_ hn hm
    intro k hk
    exact sub_nonneg.mp ((difference c₈ k hk).symm ▸ step₈_nonneg (x := (k:ℝ)⁻¹) (by positivity))
  · apply le_of_tendsto (corrected_limit (c := c₆)
      (by unfold c₆ correction; fun_prop) (by norm_num [c₆,correction]))
    filter_upwards [eventually_ge_atTop n] with m hm
    refine Nat.rel_of_forall_rel_succ_of_le_of_le (· ≥ ·) (f := corrected c₆) ?_ hn hm
    intro k hk
    exact sub_nonpos.mp ((difference c₆ k hk).symm ▸ step₆_nonpos (x := (k:ℝ)⁻¹) (by positivity))

end
end JacobsthalResearch.Precision
