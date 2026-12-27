import DotJac20261227.DayRoot170
import DotJac20261227.StrictPrimeProductUpper177

open Filter Real Finset Set JacobsthalQueue.FinalBridge226
open scoped Topology BigOperators
namespace DotJac20261227.MorningMertens1890
open DayRoot170 OddPrimeProduct177 StrictPrimeProductUpper177
open OAI.Erdos970.ErdosPrimeInputs.MertensStrong
noncomputable section

def closedInv (t : ℝ) := 1/(E*V t)
def strictInv (p : ℕ) := 1/(E*primeBase p)

/-- Strong Mertens at inclusive real cutoffs absorbs *every* fixed
power of log, not just the leading relative error. -/
theorem inclusive_log_power (a : ℝ) :
    ∀ᶠ t : ℝ in atTop, (log t)^a*|closedInv t-log t|≤1 := by
  obtain ⟨c,C,t₀,hc,_,_,hb⟩ := prime_product_strong
  have hraw := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2*(a+1)) c hc).comp
    (tendsto_sqrt_atTop.comp tendsto_log_atTop)
  have hlim : Tendsto (fun t:ℝ ↦ 2*C*((log t)^(a+1)*exp (-c*sqrt (log t)))) atTop (𝓝 0) := by
    have h := hraw.const_mul (2*C)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [rate_pos] with t ht
    simp only [Function.comp_apply,rpow_mul (sqrt_nonneg _),rpow_two,sq_sqrt ht.2.2.le]
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    normProduct_limit.eventually (lt_mem_nhds (show (1:ℝ)/2<1 by norm_num)),
    rate_pos,eventually_ge_atTop t₀] with t ht hN hpos ht₀
  have hl : 0<log t := hpos.2.2
  have hN0 : 0<normProduct t := by linarith
  have hpN : E*V t≠0 := by
    intro hh; apply hN0.ne'; simp [normProduct,hh]
  have hlin : normProduct t*(closedInv t-log t) = log t*(1-normProduct t) := by
    dsimp only [normProduct,closedInv]
    have hV : V t ≠ 0 := fun h => hpN (by simp [h])
    field_simp [E_pos.ne',hV]
  have he' := congrArg abs hlin
  rw [abs_mul,abs_of_pos hN0,abs_mul,abs_of_pos hl,abs_sub_comm 1] at he'
  have hB := hb t ht₀
  rw [←normProduct_eq_ratio] at hB
  have hhalf : |closedInv t-log t| ≤ 2*log t*|normProduct t-1| := by
    nlinarith only [he',mul_le_mul_of_nonneg_right hN.le (abs_nonneg (closedInv t-log t))]
  have hpow : (log t)^(a+1)=(log t)^a*log t := by rw [rpow_add hl,rpow_one]
  calc
    _ ≤ (log t)^a*(2*log t*(C*exp (-c*sqrt (log t)))) :=
      mul_le_mul_of_nonneg_left (hhalf.trans (mul_le_mul_of_nonneg_left hB (by positivity)))
        (rpow_nonneg hl.le _)
    _ = 2*C*((log t)^(a+1)*exp (-c*sqrt (log t))) := by rw [hpow]; ring
    _ ≤ 1 := ht.le

theorem strictInv_eq {p : ℕ} (hp : p.Prime) :
    strictInv p=closedInv p*(1-1/(p:ℝ)) := by
  have hb := (base_bounds hp.two_le).1.ne'
  have hP := (primeBase_pos p).ne'
  dsimp only [strictInv,closedInv]
  rw [product_eq_source,primeProduct_eq_strict_mul hp,show (1-1/(p:ℝ))=base p by simp [base]]
  field_simp [E_pos.ne',hb,hP]

theorem strict_closed_power (a : ℝ) :
    ∃ P₀ : ℝ, ∀ p : ℕ, P₀≤(p:ℝ) → p.Prime →
      (log (p:ℝ))^a*|closedInv p-log (p:ℝ)|≤1 ∧
      (log (p:ℝ))^a*|strictInv p-log (p:ℝ)|≤2 := by
  have hraw := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a+1) 1 (by norm_num)).comp
    tendsto_log_atTop
  have htail : ∀ᶠ t : ℝ in atTop,(log t)^a*(log t/t)≤1 := by
    filter_upwards [hraw.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),rate_pos,
      eventually_gt_atTop (0:ℝ)] with t ht hp hpos
    change (log t)^(a+1)*exp (-1*log t)<1 at ht
    rw [neg_one_mul,exp_neg,exp_log hpos,rpow_add hp.2.2,rpow_one] at ht
    simpa only [div_eq_mul_inv,mul_assoc] using ht.le
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp ((inclusive_log_power a).and (htail.and rate_pos))
  refine ⟨X₀,?_⟩
  intro p hp0 hp
  obtain ⟨hc,ht,hpos⟩ := hX₀ (p:ℝ) hp0
  have hl := hpos.2.2
  have hpr : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hb := base_bounds hp.two_le
  have hid : strictInv p-log (p:ℝ) = (closedInv p-log (p:ℝ))*base p-log (p:ℝ)/(p:ℝ) := by
    rw [strictInv_eq hp]; unfold base; ring
  have hratio : 0≤log (p:ℝ)/(p:ℝ) := div_nonneg hl.le hpr.le
  have hd : |strictInv p-log (p:ℝ)| ≤ |closedInv p-log (p:ℝ)|+log (p:ℝ)/(p:ℝ) := by
    rw [hid]
    calc
      _ ≤ |(closedInv p-log (p:ℝ))*base p|+|log (p:ℝ)/(p:ℝ)| := abs_sub _ _
      _ ≤ _ := by rw [abs_mul,abs_of_nonneg hb.1.le,abs_of_nonneg hratio]; nlinarith only [mul_le_mul_of_nonneg_left hb.2 (abs_nonneg (closedInv p-log (p:ℝ)))]
  refine ⟨hc,?_⟩
  nlinarith only [hc,ht,mul_le_mul_of_nonneg_left hd (rpow_nonneg hl.le a)]

#print axioms inclusive_log_power
#print axioms strictInv_eq
#print axioms strict_closed_power
end
end DotJac20261227.MorningMertens1890