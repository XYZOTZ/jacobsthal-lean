import DotJac20261227.DayThinActualRetention230

open Real Filter Finset JacobsthalQueue.FinalBridge226
open scoped Topology BigOperators Interval
namespace DotJac20261227.DayThinBetaIntervals230
open DotJac20261227.DayThinRates230 DotJac20261227.MorningBetaMesh170
open DotJac20261227.MorningMertens1890 DotJac20261227.OddPrimeProduct177
noncomputable section
open Classical

theorem beta_minus_pos {w:ℝ} (hv:0< log w) (p:ℕ) : 0< betaMinus w p := by
  rw [betaMinus_source]
  exact one_div_pos.mpr (mul_pos (mul_pos E_pos hv) (primeBase_pos p))

theorem beta_plus_pos {w:ℝ} (hv:0< log w) (p:ℕ) : 0< betaPlus w p := by
  rw [betaPlus_source]
  exact one_div_pos.mpr (mul_pos (mul_pos E_pos hv) (sourceV_pos _))

/-- Exact consecutive Euler-product interval of the actual prime p. -/
theorem beta_interval_identity (w:ℝ) {p:ℕ} (hp:p.Prime) :
    betaMinus w p=betaPlus w p*(1-1/(p:ℝ)) := by
  unfold betaMinus betaPlus
  rw [strictInv_eq hp]
  ring

theorem beta_interval_gap {w:ℝ} (_hv:0< log w) {p:ℕ} (hp:p.Prime) :
    betaPlus w p-betaMinus w p=betaMinus w p/((p:ℝ)-1) := by
  have hp0:0<(p:ℝ):=by exact_mod_cast hp.pos
  have hp1:1<(p:ℝ):=by exact_mod_cast hp.one_lt
  rw [beta_interval_identity w hp]
  field_simp [hp0.ne',(sub_pos.mpr hp1).ne']
  ring

/-- Genuine beta rectangles are ordered and cannot overlap in their
interiors. This uses the actual strict cutoff q and inclusive cutoff p. -/
theorem beta_interval_order {w:ℝ} (hv:0< log w) {p q:ℕ} (hpq:p< q) :
    betaPlus w p≤ betaMinus w q := by
  rw [betaPlus_source,betaMinus_source]
  apply one_div_le_one_div_of_le
    (mul_pos (mul_pos E_pos hv) (primeBase_pos q))
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg E_pos.le hv.le)
  unfold V primeBase
  simp only [base,one_div,Nat.floor_natCast]
  apply subset_product_lower
  · intro t ht
    obtain ⟨hle,hpr⟩:=Nat.mem_primesLE.mp ht
    exact mem_filter.mpr ⟨mem_range.mpr (hle.trans_lt hpq),hpr⟩
  · intro t ht
    have hh:=base_bounds (mem_filter.mp ht).2.two_le
    exact ⟨hh.1.le,hh.2⟩

/-- (1925) exact reciprocal logarithmic measure. No equal-mesh proxy. -/
theorem reciprocal_interval {w:ℝ} (hv:0< log w) {p:ℕ} (hp:p.Prime) :
    (∫ u in betaMinus w p..betaPlus w p, (1/u:ℝ))=
      log ((p:ℝ)/((p:ℝ)-1)) ∧ 1/(p:ℝ)≤ log ((p:ℝ)/((p:ℝ)-1)) := by
  have hm:=beta_minus_pos hv p
  have hP:=beta_plus_pos hv p
  have hp0:0<(p:ℝ):=by exact_mod_cast hp.pos
  have hp1:1<(p:ℝ):=by exact_mod_cast hp.one_lt
  have hratio:betaPlus w p/betaMinus w p=(p:ℝ)/((p:ℝ)-1):=by
    rw [beta_interval_identity w hp]
    field_simp [hP.ne',hp0.ne',(sub_pos.mpr hp1).ne']
  refine ⟨?_,?_⟩
  · simp_rw [one_div]
    rw [integral_inv_of_pos hm hP,hratio]
  · have hh:=log_le_sub_one_of_pos (div_pos (sub_pos.mpr hp1) hp0)
    have he:log (((p:ℝ)-1)/(p:ℝ))= -log ((p:ℝ)/((p:ℝ)-1)):=by
      rw [←log_inv,inv_div]
    rw [he] at hh
    have hratio2:((p:ℝ)-1)/(p:ℝ)-1= -(1/(p:ℝ)):=by field_simp [hp0.ne'];ring
    rw [hratio2] at hh
    linarith

/-- Uniform width in the actual small-prime growing range. The factor
x/t is bounded using log(t/w0)≤ t/w0−1 rather than a separate PNT estimate. -/
theorem actual_beta_width {δ:ℝ} (hδ:0<δ) :
    ∀ᶠ w : ℝ in atTop,∀p∈testP w δ,
      betaPlus w p-betaMinus w p≤4*(log w)^12/w := by
  have hv := tendsto_log_atTop
  have hret := (tendsto_exp_div_pow_atTop 12).comp hv
  have hret' : Tendsto (fun w:ℝ=>w/(log w)^12) atTop atTop:=by
    apply hret.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with w hw
    simp only [Function.comp_apply,exp_log hw]
  filter_upwards [uniform_beta_precision hδ,actual_x_bounds hδ,
    hret'.eventually_ge_atTop (exp 1),eventually_gt_atTop (1:ℝ),
    hv.eventually_ge_atTop 1] with w hβ hxb hsmall hw hv1
  intro p hp
  obtain ⟨hpr,_,_⟩:=hxb p hp
  let v:=log w
  let u:=w/v^12
  let X:=x w p
  have hv0:0< v:=by change 1≤ v at hv1;linarith
  have hw0:0< w:=zero_lt_one.trans hw
  have hu0:0< u:=div_pos hw0 (pow_pos hv0 _)
  have hp0:0<(p:ℝ):=by exact_mod_cast hpr.pos
  have hp2:2≤(p:ℝ):=by exact_mod_cast hpr.two_le
  have hup:u<(p:ℝ):=(mem_filter.mp hp).2
  have hlu1:1≤ log u:=by
    have hh:=log_le_log (exp_pos 1) hsmall
    simpa only [log_exp] using hh
  have hluv:log u≤ v:=by
    dsimp [u,v]
    rw [log_div hw0.ne' (pow_ne_zero 12 hv0.ne'),log_pow]
    have hn:0≤ log v:=log_nonneg hv1
    norm_num
    linarith only [hn]
  have hratio : log (p:ℝ)≤((p:ℝ)/u)*log u:=by
    have hh:=log_le_sub_one_of_pos (div_pos hp0 hu0)
    rw [log_div hp0.ne' hu0.ne'] at hh
    have hpu:1≤(p:ℝ)/u:=(one_le_div hu0).mpr hup.le
    nlinarith only [hh,mul_nonneg (show 0≤(p:ℝ)/u-1 by linarith)
      (show 0≤ log u-1 by linarith)]
  have hxup:X/(p:ℝ)≤1/u:=by
    have hh:=mul_le_mul_of_nonneg_left hluv (div_nonneg hp0.le hu0.le)
    have he:log (p:ℝ)≤(p:ℝ)/u*v:=hratio.trans hh
    change (log (p:ℝ)/v)/(p:ℝ)≤ _
    apply (div_le_iff₀ hp0).mpr
    apply (div_le_iff₀ hv0).mpr
    simpa only [mul_comm,mul_assoc,div_eq_mul_inv,one_mul] using he
  have hnear:betaMinus w p≤ X+1/v^2:=by
    linarith only [(abs_le.mp (hβ p hp)).2]
  have hβp:betaMinus w p/(p:ℝ)≤2/u:=by
    calc
      _≤(X+1/v^2)/(p:ℝ):=div_le_div_of_nonneg_right hnear hp0.le
      _=X/(p:ℝ)+(1/v^2)/(p:ℝ):=by ring
      _≤1/u+1/u:=by
        apply add_le_add hxup
        calc
          _≤1/(p:ℝ):=div_le_div_of_nonneg_right
            ((div_le_iff₀ (pow_pos hv0 _)).mpr (by nlinarith only [hv1])) hp0.le
          _≤1/u:=one_div_le_one_div_of_le hu0 hup.le
      _=2/u:=by ring
  have hβ0:0≤ betaMinus w p:=(beta_minus_pos hv0 p).le
  have hhalf:(p:ℝ)/2≤(p:ℝ)-1:=by linarith
  rw [beta_interval_gap hv0 hpr]
  calc
    _≤ betaMinus w p/((p:ℝ)/2):=div_le_div_of_nonneg_left hβ0 (half_pos hp0) hhalf
    _=2*(betaMinus w p/(p:ℝ)):=by ring
    _≤2*(2/u):=mul_le_mul_of_nonneg_left hβp (by norm_num)
    _=4*v^12/w:=by dsimp [u];field_simp [hw0.ne',hv0.ne'];ring

#print axioms beta_interval_identity
#print axioms beta_interval_gap
#print axioms beta_interval_order
#print axioms reciprocal_interval
#print axioms actual_beta_width
end
end DotJac20261227.DayThinBetaIntervals230

