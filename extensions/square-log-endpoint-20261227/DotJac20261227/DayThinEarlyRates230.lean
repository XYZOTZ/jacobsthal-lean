import DotJac20261227.DayEarlyTruncScalar230

open Filter Real Finset
open scoped Topology BigOperators
namespace DotJac20261227.DayThinEarlyRates230
open DotJac20261227.DayEarlyTruncScalar230
noncomputable section

/-- Pointwise comparison of the true source rate against its left-radius
quadrature weight. This retains the actual x(t), not a proxy rate. -/
theorem rate_at_least {v x u r : ℝ} (hv : 1 ≤ v) (hx:0 < x) (hr:1 ≤ r)
    (hxu:x ≤ u+1/v^2) (hur:u ≤ r) :
    1-(13*log v+log r)/v-1/v^3  ≤  1-(13*log v+log x)/v := by
  have hv0:0 < v:=by linarith
  have hr0:0 < r:=by linarith
  have hlog:=log_le_sub_one_of_pos (div_pos hx hr0)
  rw [log_div hx.ne' hr0.ne'] at hlog
  have hratio : x/r-1 ≤ 1/v^2:=by
    have h : x ≤ r+1/v^2:=by linarith
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ hr0).mpr
    have hh:=mul_le_mul_of_nonneg_right hr (show 0 ≤ 1/v^2 by positivity)
    nlinarith only [h,hh]
  have hd:=div_le_div_of_nonneg_right (hlog.trans hratio) hv0.le
  have he : (1/v^2)/v=1/v^3:=by ring
  rw [sub_div,he] at hd
  rw [add_div,add_div]
  linarith only [hd]

/-- The O(v) actual prefix loses at most one total rate unit, uniformly
when x is within the true beta precision of each continuous exponent. -/
theorem rate_sum_at_least (n:ℕ) (v:ℝ) (x u r:ℕ→ℝ) (hv:10 ≤ v)
    (hn:(n:ℝ) ≤ 9*v)
    (h:∀j < n,0 < x j ∧ 1 ≤ r j ∧ x j ≤ u j+1/v^2 ∧ u j ≤ r j) :
    (∑j∈range n,weightAt v (log (r j)))-1  ≤ 
      ∑j∈range n,(1-(13*log v+log (x j))/v) := by
  have hsum : (∑j∈range n,(weightAt v (log (r j))-1/v^3)) ≤ 
      ∑j∈range n,(1-(13*log v+log (x j))/v) := by
    apply sum_le_sum
    intro j hj
    obtain ⟨hx,hr,hxu,hur⟩:=h j (mem_range.mp hj)
    exact rate_at_least (by linarith) hx hr hxu hur
  rw [sum_sub_distrib] at hsum
  simp only [sum_const,card_range,nsmul_eq_mul] at hsum
  have hv0:0 < v:=by linarith
  have hnerr:(n:ℝ)*(1/v^3) ≤ 1:=by
    rw [mul_one_div]
    apply (div_le_iff₀ (pow_pos hv0 3)).mpr
    have h9 : 9 ≤ v^2:=by nlinarith only [hv]
    exact hn.trans (by nlinarith only [mul_le_mul_of_nonneg_right h9 hv0.le])
  linarith only [hsum,hnerr]

/-- Derive the source uniform start/end logarithmic scales and
quadrature slack purely from the original strict parameter inequality.
The error budget is (δ−δ²/2−3ε)v, not a new asymptotic assumption. -/
theorem quadrature_slack {δ lam μ ε:ℝ}
    (hδ:0 < δ) (hδ1:δ < 1) (hε:0 < ε) (_hεd:2*ε < δ) (_hμ:0 < μ)
    (hSlack:μ*lam+5*ε < δ-δ^2/2) :
    ∀ᶠ v:ℝ in atTop,
      ∀ l0 lm:ℝ,δ*v-1 ≤ l0→l0 ≤ δ*v+3*log v→ε*v ≤ lm→lm ≤ 2*ε*v→
      (∀ l:ℝ,lm ≤ l→l ≤ l0→0 ≤ weightAt v l ∧ weightAt v l ≤ 1)  ∧ 
      (δ-δ^2/2-3*ε)*v ≤ primitive v l0-primitive v lm-3  ∧ 
      μ*(lam*v+2*(v/sqrt (log v))+1)+ε*v  <  (δ-δ^2/2-3*ε)*v := by
  have hvlog : Tendsto (fun v:ℝ=>log v/v) atTop (𝓝 0) := by
    simpa only [rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (1:ℝ) (show 0 < (1:ℝ) by norm_num)).tendsto_div_nhds_zero
  have hsmall:=hvlog.eventually_lt_const
    (lt_min (div_pos (sub_pos.mpr hδ1) (show 0 < (16:ℝ) by norm_num)) (div_pos hε (show 0 < (40:ℝ) by norm_num)))
  have hsqrt := (tendsto_sqrt_atTop.comp tendsto_log_atTop)
  filter_upwards [hsmall,eventually_ge_atTop (10:ℝ),tendsto_log_atTop.eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (10/ε),eventually_ge_atTop (2/δ),
    hsqrt.eventually_ge_atTop (4*μ/ε),eventually_ge_atTop (2*μ/ε)] with v hlog hv hlog1 hvε hvδ hroot hvm
  intro l0 lm hl0 hlu hlm hmu
  have hv0:0 < v:=by linarith
  have hlog0:0 ≤ log v:=by linarith
  have hlogδ : 16*log v ≤ (1-δ)*v:=by
    have hh:log v/v ≤ (1-δ)/16:=hlog.le.trans (min_le_left _ _)
    have := (div_le_iff₀ hv0).mp hh
    linarith
  have hlogε : 40*log v ≤ ε*v:=by
    have hh:log v/v ≤ ε/40:=hlog.le.trans (min_le_right _ _)
    have := (div_le_iff₀ hv0).mp hh
    linarith
  have hεv:10 ≤ ε*v:=by
    have hh:10 ≤ v*ε:=(div_le_iff₀ hε).mp hvε
    linarith
  have hδv:2 ≤ δ*v:=by
    have hh:2 ≤ v*δ:=(div_le_iff₀ hδ).mp hvδ
    linarith
  have hl0n:0 ≤ l0:=by linarith
  have hlmn:0 ≤ lm:=by linarith
  have hweight:∀l:ℝ,lm ≤ l→l ≤ l0→0 ≤ weightAt v l ∧ weightAt v l ≤ 1:=by
    intro l h1 h2
    unfold weightAt
    have hL:13*log v+l ≤ v:=by linarith only [hlogδ,h2,hlu]
    exact ⟨sub_nonneg.mpr ((div_le_iff₀ hv0).mpr (by linarith)),by
      have hp:0 ≤ (13*log v+l)/v:=div_nonneg (by linarith) hv0.le
      linarith⟩
  refine ⟨hweight,?_,?_⟩
  · have hpm : primitive v lm ≤ lm:=by
      unfold primitive
      have hq : 0 ≤ (13*log v*lm+lm^2/2)/v:=by positivity
      linarith
    let a:=δ*v-1
    have ha:0 ≤ a:=by dsimp [a];linarith
    have ha0:a ≤ l0:=hl0
    have haP:primitive v a ≤ primitive v l0:=by
      have hdiff:primitive v l0-primitive v a=(l0-a)*(1-(13*log v+(l0+a)/2)/v):=by
        unfold primitive
        field_simp [hv0.ne']
        ring
      have hnum:13*log v+(l0+a)/2 ≤ v:=by
        dsimp only [a]
        linarith only [hlu,hlogδ,hlog0]
      have hn:0 ≤ 1-(13*log v+(l0+a)/2)/v:=sub_nonneg.mpr
        ((div_le_iff₀ hv0).mpr (by linarith))
      have hp:=mul_nonneg (sub_nonneg.mpr ha0) hn
      linarith only [hdiff,hp]
    have hpa : (δ-δ^2/2)*v-13*log v-2 ≤ primitive v a := by
      have hidentity:primitive v a =
          (δ-δ^2/2)*v-1+δ-13*δ*log v+(13*log v-1/2)/v:=by
        unfold primitive a
        field_simp [hv0.ne']
        ring
      have hq:0 ≤ (13*log v-1/2)/v:=div_nonneg (by linarith) hv0.le
      have hd:δ*log v ≤ log v:=by nlinarith only [mul_nonneg (sub_nonneg.mpr hδ1.le) hlog0]
      linarith only [hidentity,hq,hd,hδ]
    linarith only [haP,hpa,hpm,hmu,hεv,hlogε]
  · have hs0 : 0 < sqrt (log v):=sqrt_pos.mpr (by linarith)
    have haBound: μ*(2*(v/sqrt (log v))) ≤ ε*v/2:=by
      have hh:4*μ ≤ sqrt (log v)*ε:=(div_le_iff₀ hε).mp hroot
      have he: μ*(2*(v/sqrt (log v)))=(2*μ*v)/sqrt (log v):=by ring
      rw [he]
      apply (div_le_iff₀ hs0).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hh hv0.le]
    have hmBound:μ ≤ ε*v/2:=by
      have hh:2*μ ≤ v*ε:=(div_le_iff₀ hε).mp hvm
      nlinarith
    have hsl:=mul_lt_mul_of_pos_right hSlack hv0
    nlinarith only [haBound,hmBound,hsl]

#print axioms rate_at_least
#print axioms rate_sum_at_least
#print axioms quadrature_slack
end
end DotJac20261227.DayThinEarlyRates230
