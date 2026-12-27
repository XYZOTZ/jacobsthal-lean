import DotJac20261227.MorningBetaMesh170

open Filter Real Finset JacobsthalQueue.FinalBridge226
open scoped Topology BigOperators
namespace DotJac20261227.DayInnerMesh170
open DotJac20261227.DayRoot170 DotJac20261227.MorningMertens1890
open DotJac20261227.OddPrimeProduct177 DotJac20261227.MorningBetaMesh170
open OAI.Erdos970.ErdosPrimeInputs.MertensStrong
noncomputable section

/-- Retain a true exponential error in sqrt(log t), rather than the weaker
fixed inverse-log powers. This extra uniformity is essential when the
second recursion starts at exponent D₀=(log w)^4. -/
theorem inclusive_exp_precision :
    ∃ c : ℝ,0< c ∧ ∀ᶠ t : ℝ in atTop,
      |closedInv t-log t|≤ exp (-c*sqrt (log t)) := by
  obtain ⟨c,C,t₀,hc,_,_,hb⟩ := prime_product_strong
  let a := c/2
  have ha : 0< a := half_pos hc
  have hraw := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 a ha).comp
    (tendsto_sqrt_atTop.comp tendsto_log_atTop)
  have hlim : Tendsto (fun t:ℝ=>2*C*(log t*exp (-a*sqrt (log t)))) atTop (𝓝 0) := by
    have h := hraw.const_mul (2*C)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [rate_pos] with t ht
    simp only [Function.comp_apply,rpow_two,sq_sqrt ht.2.2.le]
  refine ⟨a,ha,?_⟩
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    normProduct_limit.eventually (lt_mem_nhds (show (1:ℝ)/2<1 by norm_num)),
    rate_pos,eventually_ge_atTop t₀] with t ht hN hpos ht₀
  have hl : 0< log t := hpos.2.2
  have hN0 : 0< normProduct t := by linarith
  have hpN : E*V t≠0 := by
    intro hh; apply hN0.ne'; simp [normProduct,hh]
  have hlin : normProduct t*(closedInv t-log t)=log t*(1-normProduct t) := by
    dsimp only [normProduct,closedInv]
    have hV : V t≠0 := fun h=> hpN (by simp [h])
    field_simp [E_pos.ne',hV]
  have he' := congrArg abs hlin
  rw [abs_mul,abs_of_pos hN0,abs_mul,abs_of_pos hl,abs_sub_comm 1] at he'
  have hB := hb t ht₀
  rw [←normProduct_eq_ratio] at hB
  have hhalf : |closedInv t-log t|≤2*log t*|normProduct t-1| := by
    nlinarith only [he',mul_le_mul_of_nonneg_right hN.le (abs_nonneg (closedInv t-log t))]
  calc
    _≤2*log t*(C*exp (-c*sqrt (log t))) :=
      hhalf.trans (mul_le_mul_of_nonneg_left hB (by positivity))
    _=(2*C*(log t*exp (-a*sqrt (log t))))*exp (-a*sqrt (log t)) := by
      rw [show -c*sqrt (log t)=(-a*sqrt (log t))+(-a*sqrt (log t)) by dsimp [a]; ring,
        exp_add]
      ring
    _≤ exp (-a*sqrt (log t)) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.le (exp_pos _).le

/-- Closed and strict cutoff differ by the exact prime Euler jump. Both
retain a common true square-root exponential estimate. -/
theorem strict_closed_exp_precision :
    ∃ c P₀ : ℝ,0< c ∧ ∀ p : ℕ,P₀≤(p:ℝ) → p.Prime →
      |closedInv p-log (p:ℝ)|≤ exp (-c*sqrt (log (p:ℝ))) ∧
      |strictInv p-log (p:ℝ)|≤2*exp (-c*sqrt (log (p:ℝ))) := by
  obtain ⟨c,hc,hclosed⟩ := inclusive_exp_precision
  have hraw := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1/2) (by norm_num)).comp
    tendsto_log_atTop
  have htail : ∀ᶠ t : ℝ in atTop,log t/t≤ exp (-(1/2:ℝ)*log t) := by
    filter_upwards [hraw.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),rate_pos,
      eventually_gt_atTop (0:ℝ)] with t ht hp hpos
    change (log t)^(1:ℝ)*exp (-(1/2:ℝ)*log t)<1 at ht
    rw [rpow_one] at ht
    have hm := mul_le_mul_of_nonneg_right ht.le (exp_pos (-(1/2:ℝ)*log t)).le
    rw [mul_assoc,←exp_add,show -(1/2:ℝ)*log t+(-(1/2:ℝ)*log t) = -log t by ring,
      exp_neg,exp_log hpos,one_mul] at hm
    simpa only [div_eq_mul_inv] using hm
  have hlarge := (tendsto_sqrt_atTop.comp tendsto_log_atTop).eventually_ge_atTop (2*c)
  obtain ⟨P₀,hP₀⟩ := eventually_atTop.mp (hclosed.and (htail.and (hlarge.and rate_pos)))
  refine ⟨c,P₀,hc,?_⟩
  intro p hp0 hp
  obtain ⟨hC,hT,hL,hpos⟩ := hP₀ (p:ℝ) hp0
  have hl := hpos.2.2
  have hroot := sq_sqrt hl.le
  change 2*c≤ sqrt (log (p:ℝ)) at hL
  have hpr : (0:ℝ)< p := by exact_mod_cast hp.pos
  have hb := base_bounds hp.two_le
  have htexp : exp (-(1/2:ℝ)*log (p:ℝ))≤ exp (-c*sqrt (log (p:ℝ))) := by
    apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hL (sqrt_nonneg (log (p:ℝ))),hroot]
  have hid : strictInv p-log (p:ℝ)=(closedInv p-log (p:ℝ))*base p-log (p:ℝ)/(p:ℝ) := by
    rw [strictInv_eq hp]; unfold base; ring
  have hratio : 0≤ log (p:ℝ)/(p:ℝ) := div_nonneg hl.le hpr.le
  refine ⟨hC,?_⟩
  rw [hid]
  calc
    _≤|(closedInv p-log (p:ℝ))*base p|+|log (p:ℝ)/(p:ℝ)| := abs_sub _ _
    _≤|closedInv p-log (p:ℝ)|+log (p:ℝ)/(p:ℝ) := by
      rw [abs_mul,abs_of_nonneg hb.1.le,abs_of_nonneg hratio]
      nlinarith only [mul_le_mul_of_nonneg_left hb.2 (abs_nonneg (closedInv p-log (p:ℝ)))]
    _≤2*exp (-c*sqrt (log (p:ℝ))) := by linarith only [hC,hT.trans htexp]

/-- Literal Γ/10 precision for every prime whose exponent log_w p is at
least v⁴, where v=log w. Not a fixed δ power approximation. -/
theorem inner_uniform_mesh :
    ∀ᶠ w : ℝ in atTop,∀ p : ℕ,p.Prime → (log w)^4≤ log (p:ℝ)/log w →
      |betaPlus w p-log (p:ℝ)/log w|≤(1/w^10)/10 ∧
      |betaMinus w p-log (p:ℝ)/log w|≤(1/w^10)/10 := by
  obtain ⟨c,P₀,hc,hprec⟩ := strict_closed_exp_precision
  have hvT := tendsto_log_atTop.eventually_ge_atTop (max 1 (11/c))
  have hP := (tendsto_pow_atTop (by norm_num : 5≠0)).comp tendsto_log_atTop
  filter_upwards [hvT,hP.eventually_ge_atTop P₀,eventually_ge_atTop (20:ℝ)] with w hv hP hw
  intro p hp hx
  have hv1 : 1≤ log w := (le_max_left _ _).trans hv
  have hvc : 11/c≤ log w := (le_max_right _ _).trans hv
  have hv0 : 0< log w := by linarith
  have hw0 : 0< w := by linarith
  have hlog : (log w)^5≤ log (p:ℝ) := by
    have h := (le_div_iff₀ hv0).mp hx
    rw [show (log w)^5=(log w)^4*log w by ring]
    exact h
  have hpr : (0:ℝ)< p := by exact_mod_cast hp.pos
  change P₀≤(log w)^5 at hP
  have hp0 : P₀≤(p:ℝ) := by linarith only [hP,hlog,log_le_sub_one_of_pos hpr]
  obtain ⟨hplus,hminus⟩ := hprec p hp0 hp
  have hsqrt : (log w)^2≤ sqrt (log (p:ℝ)) := by
    have hvpow : (log w)^4≤(log w)^5 := pow_le_pow_right₀ hv1 (by norm_num)
    have hh := hvpow.trans hlog
    apply le_of_not_gt
    intro h
    have hpLog : 0≤ log (p:ℝ) := (show 0≤(log w)^4 by positivity).trans hh
    nlinarith only [sq_sqrt hpLog,sq_nonneg ((log w)^2-sqrt (log (p:ℝ))),
      mul_pos (sub_pos.mpr h) (show 0<(log w)^2+sqrt (log (p:ℝ)) by positivity),hh]
  have hdecay : 2*exp (-c*sqrt (log (p:ℝ)))≤(1/w^10)/10 := by
    have hvcoef : 11≤ c*log w := by
      have := (div_le_iff₀ hc).mp hvc
      linarith
    have hx : -c*sqrt (log (p:ℝ))≤-(11*log w) := by
      nlinarith only [mul_le_mul_of_nonneg_left hsqrt hc.le,mul_le_mul_of_nonneg_right hvcoef hv0.le]
    calc
      _≤2*exp (-(11*log w)) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hx) (by norm_num)
      _=2/w^11 := by rw [exp_neg,show (11:ℝ)=((11:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log hw0]; ring
      _≤1/(10*w^10) := by
        apply (div_le_div_iff₀ (show 0< w^11 by positivity) (show 0<10*w^10 by positivity)).mpr
        have h := mul_le_mul_of_nonneg_left hw (show 0≤ w^10 by positivity)
        rw [show w^11=w^10*w by ring]
        nlinarith only [h]
      _=(1/w^10)/10 := by field_simp [hw0.ne']
  constructor
  · change |closedInv p/log w-log (p:ℝ)/log w|≤_
    rw [←sub_div,abs_div,abs_of_pos hv0]
    exact ((div_le_self (abs_nonneg _) hv1).trans hplus).trans
      (by linarith only [hdecay,exp_pos (-c*sqrt (log (p:ℝ)))])
  · change |strictInv p/log w-log (p:ℝ)/log w|≤_
    rw [←sub_div,abs_div,abs_of_pos hv0]
    exact ((div_le_self (abs_nonneg _) hv1).trans hminus).trans hdecay

theorem inner_uniform_source_cell :
    ∀ᶠ w : ℝ in atTop, ∀ (p : ℕ) (l R : ℝ), p.Prime → (log w)^4≤ l →
      log w*l≤ log (p:ℝ) → log (p:ℝ)≤ log w*l+1/w^20 →
      let Γ := 1/w^10
      let y := l-Γ
      y≤ betaMinus w p ∧
      (R<3*l-Γ/2 → R≤3*betaMinus w p) ∧
      (3*l-Γ/2≤ R → 2*betaPlus w p≤ R-y) := by
  filter_upwards [inner_uniform_mesh,eventually_ge_atTop (1000:ℝ),
    tendsto_log_atTop.eventually_ge_atTop (1:ℝ)] with w hm hw hv
  intro p l R hp hl hL hU
  dsimp only
  have hw0 : 0< w := by linarith
  have hv0 : 0< log w := by linarith
  have h1 : 1≤ w := by linarith
  have h10 : 10≤ w^10 := (show 10≤ w by linarith).trans (le_self_pow₀ h1 (by norm_num))
  have hw10 : 0< w^10 := by positivity
  have hden : 10*w^10≤ w^20 := by
    calc
      _ ≤ w^10*w^10 := mul_le_mul_of_nonneg_right h10 hw10.le
      _ = _ := by ring
  have hξ : 1/w^20≤(1/w^10)/10 := by
    calc
      _ ≤ 1/(10*w^10) := one_div_le_one_div_of_le (by positivity) hden
      _ = _ := by field_simp [hw0.ne']
  have hG : 0≤(1/w^10)/10 := by positivity
  have hscale : l≤ log (p:ℝ)/log w := (le_div_iff₀ hv0).mpr (by linarith only [hL,mul_comm l (log w)])
  have htop : log (p:ℝ)/log w≤ l+(1/w^10)/10 := by
    apply (div_le_iff₀ hv0).mpr
    nlinarith only [hU,hξ,mul_le_mul_of_nonneg_left hv hG]
  obtain ⟨hplus,hminus⟩ := hm p hp (hl.trans hscale)
  have hA := (abs_le.mp hplus).2
  have hB := (abs_le.mp hminus).1
  refine ⟨by linarith,?_,?_⟩
  · intro hr; linarith
  · intro hr; linarith

end
end DotJac20261227.DayInnerMesh170
