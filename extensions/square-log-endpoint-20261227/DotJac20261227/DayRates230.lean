import DotJac20261227.MorningBetaMesh170
import DotJac20261227.DayLossScale170

open Real Filter Finset JacobsthalQueue.FinalBridge226
open scoped Topology BigOperators
namespace DotJac20261227.DayRates230
open DotJac20261227.MorningBetaMesh170 DotJac20261227.MorningMertens1890
noncomputable section
open Classical

def testP (w δ:ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊w^(w^δ)⌋₊).filter (fun p=>w/(log w)^12<(p:ℝ))

def x (w:ℝ) (p:ℕ) := log (p:ℝ)/log w
def rate (w:ℝ) (p:ℕ) := 1-(13*log (log w)+log (x w p))/log w
def Δ (w:ℝ) (p:ℕ) := (p:ℝ)/w^(rate w p)

theorem log_div_tends_zero : Tendsto (fun v:ℝ=>log v/v) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (1:ℝ)
    (show 0<(1:ℝ) by norm_num)).tendsto_div_nhds_zero
  simpa only [rpow_one] using h

/-- Actual moving prime universe and its exact exponents.
In particular the lower bound is a constant .9, not w^fixedPositive. -/
theorem actual_x_bounds {δ:ℝ} (_hδ:0<δ) :
    ∀ᶠ w : ℝ in atTop, ∀ p∈testP w δ,p.Prime ∧
      (9/10:ℝ)≤x w p ∧ x w p≤w^δ := by
  filter_upwards [(log_div_tends_zero.comp tendsto_log_atTop).eventually_lt_const
    (show (0:ℝ)<1/240 by norm_num),eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually_ge_atTop (2:ℝ)] with w hs hw hv
  intro p hp
  let v:=log w
  have hw0:0<w:=zero_lt_one.trans hw
  have hv0:0<v:=by change 2≤v at hv;linarith
  have hp0:0<(p:ℝ):=by exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.pos
  obtain ⟨hpt,hprime⟩:=Nat.mem_primesLE.mp (mem_filter.mp hp).1
  have hlo : w/v^12<(p:ℝ):=(mem_filter.mp hp).2
  have hhi : (p:ℝ)≤w^(w^δ):=(Nat.le_floor_iff' hprime.ne_zero).mp hpt
  have hloglo := log_lt_log (div_pos hw0 (pow_pos hv0 _)) hlo
  rw [log_div hw0.ne' (pow_ne_zero 12 hv0.ne'),log_pow] at hloglo
  have hsmall : log v < v/240:=by
    change log v/v<1/240 at hs
    have hh:log v<(1/240:ℝ)*v:=(div_lt_iff₀ hv0).mp hs
    linarith
  refine ⟨hprime,?_,?_⟩
  · apply (le_div_iff₀ hv0).mpr
    change (9/10:ℝ)*v≤log (p:ℝ)
    change v-12*log v<log (p:ℝ) at hloglo
    linarith only [hloglo,hsmall,hv0]
  · apply (div_le_iff₀ hv0).mpr
    have hh:=log_le_log hp0 hhi
    rw [log_rpow hw0] at hh
    simpa only [v,mul_comm] using hh

theorem rate_identity {w:ℝ} {p:ℕ} (hw :1<w) (hx:0<x w p) :
    w^(rate w p)=w/((log w)^13*x w p) := by
  let v:=log w
  have hw0:0<w:=zero_lt_one.trans hw
  have hv0:0<v:=log_pos hw
  rw [rpow_def_of_pos hw0]
  have he : log w*rate w p=v-(13*log v+log (x w p)) := by
    unfold rate
    change v*(1-(13*log v+log (x w p))/v)=v-(13*log v+log (x w p))
    field_simp [hv0.ne']
  rw [he,exp_sub,exp_add,exp_log hw0,exp_log hx]
  rw [show exp (13*log v)=v^13 by
    rw [show (13:ℝ)=((13:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log hv0]]

/-- Actual c∈[b0,1), exact sampling probability, and strict Δ>1. -/
theorem actual_sampling_rates {δ:ℝ} (hδ:0<δ) (hδ':δ<1) :
    ∀ᶠ w:ℝ in atTop,∀p∈testP w δ,
      p.Prime ∧ (9/10:ℝ)≤x w p ∧ x w p≤w^δ ∧
      (1-δ)/2≤rate w p ∧ rate w p<1 ∧ 1<Δ w p ∧
      (p:ℝ)=Δ w p*w^(rate w p) ∧
      Δ w p/(p:ℝ)≤exp (-((1-δ)/2)*log w) ∧
      log (Δ w p)=log (p:ℝ)-log w*rate w p := by
  filter_upwards [actual_x_bounds hδ,(log_div_tends_zero.comp tendsto_log_atTop).eventually_lt_const
    (show 0<(1-δ)/26 by linarith),eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually_ge_atTop (2:ℝ)] with w hxb hsm hw hv
  intro p hp
  obtain ⟨hprime,hxl,hxu⟩:=hxb p hp
  let v:=log w
  let X:=x w p
  have hw0:0<w:=zero_lt_one.trans hw
  have hv0:0<v:=by change 2≤v at hv;linarith
  have hx0:0<X:=lt_of_lt_of_le (by norm_num) hxl
  have hp0:0<(p:ℝ):=by exact_mod_cast hprime.pos
  have hlogx : log X≤δ*v:=by
    have hh:=log_le_log hx0 hxu
    rwa [log_rpow hw0] at hh
  have hlogsmall : 13*log v≤(1-δ)/2*v:=by
    change log v/v<(1-δ)/26 at hsm
    have hh:log v<(1-δ)/26*v:=(div_lt_iff₀ hv0).mp hsm
    linarith only [hh]
  have hc : (1-δ)/2≤rate w p:=by
    unfold rate
    change (1-δ)/2≤1-(13*log v+log X)/v
    apply le_sub_comm.mp
    apply (div_le_iff₀ hv0).mpr
    nlinarith only [hlogx,hlogsmall]
  have hVX : 1<v*X:=by
    change 2≤v at hv
    have hh := mul_le_mul_of_nonneg_right hv hx0.le
    nlinarith only [hh,hxl]
  have hlogVX : 0<log v+log X:=by
    rw [←log_mul hv0.ne' hx0.ne']
    exact log_pos hVX
  have hc1 : rate w p<1:=by
    unfold rate
    change 1-(13*log v+log X)/v<1
    have hlv:0≤log v:=log_nonneg (by change 2≤v at hv;linarith)
    have hh:0<(13*log v+log X)/v:=div_pos (by linarith only [hlogVX,hlv]) hv0
    linarith
  have hrpow := rate_identity hw hx0
  have hpow0:0<w^(rate w p):=rpow_pos_of_pos hw0 _
  have hpowLt : w^(rate w p)<w/v^12:=by
    rw [hrpow]
    apply div_lt_div_of_pos_left hw0 (pow_pos hv0 _)
    rw [show v^13*X=v^12*(v*X) by ring]
    exact (lt_mul_iff_one_lt_right (pow_pos hv0 12)).mpr hVX
  have hpL : w/v^12<(p:ℝ):=(mem_filter.mp hp).2
  have hΔ1 : 1<Δ w p:= (one_lt_div hpow0).mpr (hpowLt.trans hpL)
  have hidentity:(p:ℝ)=Δ w p*w^(rate w p):=by
    unfold Δ
    field_simp [hpow0.ne']
  have hratio : Δ w p/(p:ℝ)≤exp (-((1-δ)/2)*log w) := by
    have he : Δ w p/(p:ℝ)=exp (-(rate w p)*v):=by
      unfold Δ
      rw [rpow_def_of_pos hw0]
      change (p:ℝ)/exp (v*rate w p)/(p:ℝ)=exp (-(rate w p)*v)
      rw [show -(rate w p)*v = -(v*rate w p) by ring,exp_neg]
      field_simp [hp0.ne']
    rw [he]
    exact exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hc hv0.le])
  have hlogΔ : log (Δ w p)=log (p:ℝ)-log w*rate w p:=by
    unfold Δ
    rw [log_div hp0.ne' hpow0.ne',log_rpow hw0]
    ring
  exact ⟨hprime,hxl,hxu,hc,hc1,hΔ1,hidentity,hratio,hlogΔ⟩

/-- Mertens at the actual small-prime growing range x≥.9:
enough for an O(v)-length path with total error ≤1. -/
theorem uniform_beta_precision {δ:ℝ} (hδ:0<δ) :
    ∀ᶠ w:ℝ in atTop,∀p∈testP w δ,
      |betaMinus w p-x w p|≤1/(log w)^2 := by
  obtain ⟨P₀,hP₀⟩:=strict_closed_power 3
  filter_upwards [actual_x_bounds hδ,tendsto_log_atTop.eventually_ge_atTop
    (max 10 (2*P₀+2)),eventually_gt_atTop (1:ℝ)] with w hxb hv hw
  intro p hp
  obtain ⟨hprime,hxl,_⟩:=hxb p hp
  let v:=log w
  have hw0:0<w:=zero_lt_one.trans hw
  have hv10:10≤v:=(le_max_left _ _).trans hv
  have hv0:0<v:=by linarith
  have hplog:(9/10:ℝ)*v≤log (p:ℝ):=(le_div_iff₀ hv0).mp hxl
  have hp0:0<(p:ℝ):=by exact_mod_cast hprime.pos
  have hpP:P₀≤(p:ℝ):=by
    have hh : 2*P₀+2≤v:=(le_max_right _ _).trans hv
    linarith only [hh,hplog,log_le_sub_one_of_pos hp0,hv10]
  have hm: (log (p:ℝ))^(3:ℕ)*|strictInv p-log (p:ℝ)|≤2:=by
    simpa only [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast] using
      (hP₀ p hpP hprime).2
  have hpower : 2*v≤(log (p:ℝ))^3 := by
    have hh := pow_le_pow_left₀ (show 0≤(9/10:ℝ)*v by positivity) hplog 3
    have hvv:100≤v*v:=by nlinarith only [hv10,mul_nonneg (show 0≤v-10 by linarith) hv0.le]
    have hcub := mul_le_mul_of_nonneg_right hvv hv0.le
    nlinarith only [hh,hcub,hv0]
  have hb : |strictInv p-log (p:ℝ)|≤1/v:=by
    apply (le_div_iff₀ hv0).mpr
    nlinarith only [hm,mul_le_mul_of_nonneg_right hpower
      (abs_nonneg (strictInv p-log (p:ℝ)))]
  unfold betaMinus x
  rw [←sub_div,abs_div,abs_of_pos hv0]
  calc
    _≤(1/v)/v := div_le_div_of_nonneg_right hb hv0.le
    _=1/v^2 := by ring

theorem betaMinus_monotone {w:ℝ} (hv:0<log w) : Monotone (betaMinus w) := by
  intro p q hpq
  rw [betaMinus_source,betaMinus_source]
  apply one_div_le_one_div_of_le
    (mul_pos (mul_pos E_pos hv) (OddPrimeProduct177.primeBase_pos q))
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg E_pos.le hv.le)
  unfold OddPrimeProduct177.primeBase
  apply OddPrimeProduct177.subset_product_lower
  · intro t ht
    obtain ⟨hlo,hpr⟩:=mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hlo).trans_le hpq),hpr⟩
  · intro t ht
    have hh:=OddPrimeProduct177.base_bounds (mem_filter.mp ht).2.two_le
    exact ⟨hh.1.le,hh.2⟩

theorem root_beta_cap {w δ:ℝ} (hv:0<log w) {p:ℕ} (hp:p∈testP w δ) :
    betaMinus w p≤1/(E*log w*V (w^(w^δ))) := by
  obtain ⟨hple,hprime⟩:=Nat.mem_primesLE.mp (mem_filter.mp hp).1
  rw [betaMinus_source]
  apply one_div_le_one_div_of_le
    (mul_pos (mul_pos E_pos hv) (sourceV_pos _))
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg E_pos.le hv.le)
  unfold V OddPrimeProduct177.primeBase
  simp only [OddPrimeProduct177.base,one_div]
  apply OddPrimeProduct177.subset_product_lower
  · intro t ht
    obtain ⟨hlo,hpr⟩:=mem_filter.mp ht
    exact Nat.mem_primesLE.mpr ⟨(mem_range.mp hlo).le.trans hple,hpr⟩
  · intro t ht
    have hh:=OddPrimeProduct177.base_bounds (Nat.mem_primesLE.mp ht).2.two_le
    exact ⟨hh.1.le,hh.2⟩

#print axioms betaMinus_monotone
#print axioms root_beta_cap
#print axioms actual_x_bounds
#print axioms rate_identity
#print axioms actual_sampling_rates
#print axioms uniform_beta_precision
end
end DotJac20261227.DayRates230



