import DotJac20261227.DayCanonicalRetention230

open Real Filter Finset JacobsthalQueue.FinalBridge226
open scoped BigOperators Topology
namespace DotJac20261227.DayCanonicalActualRetention230
open DotJac20261227.DayRates230 DotJac20261227.DayCanonicalRetention230
open DotJac20261227.MorningBetaMesh170 DotJac20261227.OddPrimeProduct177
noncomputable section
open Classical

def parameterA (w:ℝ) := log w/sqrt (log (log w))
def height (w:ℝ) := ⌈8*log w⌉₊
def cutoffBeta (w δ:ℝ) := 1/(E*log w*V (w^(w^δ)))

/-- Source §173 discrete walk, the actual moving prime universe, exact
strict beta decrement and sampling rate (1918)–(1920). -/
abbrev ActualWalk (w δ R lam:ℝ) (e₀:Bool) :=
  Walk (testP w δ) (betaMinus w) (rate w) R (cutoffBeta w δ)
    (lam*log w) (parameterA w) (log w) (height w) e₀

theorem A_bounds {w:ℝ} (hv:10≤ log w) (hl:1≤ log (log w)) :
    2≤ parameterA w ∧ parameterA w ≤  log w ∧ (height w:ℝ)≤9*log w := by
  let v:=log w
  let s:=sqrt (log v)
  have hv0:0< v:=by change 10≤ v at hv;linarith
  have hl0:0< log v:=by change 1≤ log v at hl;linarith
  have hs0:0< s:=sqrt_pos.mpr hl0
  have he:s^2=log v:=sq_sqrt hl0.le
  have hs1:1≤ s:=by
    by_contra! hn
    have hh:=mul_lt_mul_of_pos_right hn hs0
    nlinarith only [hh,hn,he,hl]
  have hsl:s ≤  v/2:=by
    have hlv:log v ≤  v-1:=log_le_sub_one_of_pos hv0
    have hv10:10≤ v:=hv
    have hsq:log v ≤ (v/2)^2:=by
      nlinarith only [hlv,mul_nonneg (show 0≤ v-8 by linarith) hv0.le,hv10]
    by_contra! hn
    have hh:=mul_lt_mul_of_pos_right hn hs0
    have hh2:=mul_lt_mul_of_pos_left hn (half_pos hv0)
    nlinarith only [hh,hh2,he,hsq]
  refine ⟨?_,?_,?_⟩
  · change 2≤ v/s
    apply (le_div_iff₀ hs0).mpr
    linarith only [hsl]
  · change v/s ≤  v
    exact div_le_self hv0.le hs1
  · have hh := (Nat.ceil_lt_add_one (show 0≤8*v by positivity)).le
    exact hh.trans (by change 10≤ v at hv;linarith)

 /-- Genuine (1921) at every nonempty retained testing column, for all
actual moving prime assignments and exact common J with (1917)'s lower
scale. No truncated-total (1922) premise. -/
theorem actual_retained_product_bound {δ lam:ℝ} (hδ:0<δ) (hδ':δ < 1) (hlamBound:lam ≤ 3/2) :
    ∀ᶠ w:ℝ in atTop,∀ (R J:ℝ) (e₀:Bool),
      0< J → R-lam*log w-1≤ log J/log w →
      (if e₀ then 2*cutoffBeta w δ ≤  R else cutoffBeta w δ ≤  R) →
      ∀(I:List ℕ) (r b C:ℝ) (e:Bool) (p:ℕ),
      ActualWalk w δ R lam e₀ I r b C e →
      I.length <  height w →
      ¬(r ≤ 10*log w ∧ C <  lam*log w+2*parameterA w) →
      p∈testP w δ → (∀t∈I,p <  t) →
      (e=true∨3*betaMinus w p <  r) →
      ((I++[p]).map (Δ w)).prod ≤ 
        J*exp (-(log w*(parameterA w/2+(2:ℝ)/5*x w p))) := by
  filter_upwards [actual_sampling_rates hδ hδ',uniform_beta_precision hδ,
    tendsto_log_atTop.eventually_ge_atTop (10:ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (1:ℝ)] with w hrate hβ hv hl
  intro R J e₀ hJ hJlog hBdom I r b C e p hpath hlen hnot hp hord hkeep
  let v:=log w
  have hv0:0< v:=by change 10≤ v at hv;linarith
  obtain ⟨hA,hAv,hh⟩:=A_bounds hv hl
  have hg:lam*v ≤ (3/2:ℝ)*v:=mul_le_mul_of_nonneg_right hlamBound hv0.le
  have hmono:=betaMinus_monotone hv0
  have hB:∀p∈testP w δ,betaMinus w p ≤  cutoffBeta w δ:=fun p hp=>root_beta_cap hv0 hp
  have hc:∀p∈testP w δ,0≤ rate w p:=fun p hp=>(show 0≤(1-δ)/2 by linarith).trans
    (hrate p hp).2.2.2.1
  have hd:∀p∈testP w δ,0<Δ w p:=fun p hp=>zero_lt_one.trans (hrate p hp).2.2.2.2.2.1
  have hx:∀p∈testP w δ,0≤ x w p:=fun p hp=>(show 0≤(9/10:ℝ) by norm_num).trans
    (hrate p hp).2.1
  have hβ0:∀p∈testP w δ,0≤ betaMinus w p:=by
    intro p _
    rw [betaMinus_source]
    exact one_div_nonneg.mpr (mul_nonneg (mul_nonneg E_pos.le hv0.le) (primeBase_pos p).le)
  have hlog:∀p∈testP w δ,log (Δ w p)=v*(x w p-rate w p):=by
    intro p hp
    have hh := (hrate p hp).2.2.2.2.2.2.2.2
    have he : v*x w p=log (p:ℝ):=by
      unfold x
      change v*(log (p:ℝ)/v)=_
      field_simp [hv0.ne']
    rw [mul_sub,he]
    exact hh
  exact retained_product_bound hv hA hAv hg hh hJ hJlog hmono hB hc hd hβ0 hx hβ hlog hBdom
    hpath hlen hnot hp hord hkeep

#print axioms A_bounds
#print axioms actual_retained_product_bound
end
end DotJac20261227.DayCanonicalActualRetention230


