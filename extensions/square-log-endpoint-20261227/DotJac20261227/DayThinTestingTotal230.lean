import DotJac20261227.DayThinEarlyUnion230
import DotJac20261227.DayThinTestingDepth230

open Real Filter Finset
open scoped Topology BigOperators
namespace DotJac20261227.DayThinTestingTotal230
open DotJac20261227.DayThinTestingLeaves230 DotJac20261227.DayThinTestingDepth230
open DotJac20261227.DayThinActualRetention230 DotJac20261227.DayThinBetaWalkFields230
open DotJac20261227.DayThinBetaRectangle230 DotJac20261227.DayThinEarlyUnion230
open DotJac20261227.DayEarlyBadPrefix230 DotJac20261227.Eq1906PinnedWeights
noncomputable section
open Classical

def terminalMass (w δ R lam:ℝ) (e₀:Bool) : ℝ :=
  ∑ n∈range (height w+1),∑I∈terminalAt w δ R lam e₀ n,pathWeight I

/-- The empty column cannot be a true truncated leaf at large w. -/
theorem empty_not_terminal {δ:ℝ} (hδ:0  <  δ) :
    ∀ᶠ w:ℝ in atTop,∀R lam:ℝ,∀e₀:Bool,(4/5:ℝ)*w^δ  ≤  R→
      terminalAt w δ R lam e₀ 0=∅ := by
  have ht := (isLittleO_log_rpow_atTop hδ).bound (show (0:ℝ) < 1/20 by norm_num)
  filter_upwards [ht,eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop (1:ℝ)] with w hlarge hw hv
  intro R lam e₀ hR
  have hw0:=zero_lt_one.trans hw
  have hv0:=log_pos hw
  simp only [Real.norm_eq_abs,abs_of_pos hv0,abs_of_pos (rpow_pos_of_pos hw0 _)] at hlarge
  have hN:0 < height w:=Nat.ceil_pos.mpr (by positivity)
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro I hi
  obtain ⟨hlen,r,b,C,e,hpath,hstop⟩:=terminalAt_iff.mp hi
  rcases hstop with hbad|hbad
  · omega
  · have hh: r=R:=by
      have :=(walk_index_fields hpath).2.2.2.1
      rw [hlen,range_zero,sum_empty,sub_zero] at this
      exact this
    rw [hh] at hbad
    linarith only [hR,hlarge,hbad.1,hv]

/-- A fixed-length compact tail has an explicit harmless polynomial
prefactor; summing all the short lengths costs one extra v, which is
fully absorbed by the genuine exponential failure estimate. -/
theorem whole_terminal_bound {δ lam ε:ℝ}
    (hδ:0 < δ) (hδ1:δ < 1) (hε:0 < ε) (hεd:2*ε < δ)
    (hSlack:μ*lam+5*ε < δ-δ^2/2) :
    ∃c C:ℝ,0 < c  ∧  0 ≤ C  ∧  ∀ᶠ w:ℝ in atTop,∀R:ℝ,∀e₀:Bool,
      (4/5:ℝ)*w^δ  ≤  R→R  ≤  2*w^δ*(log w)^2→
      (if e₀ then 2*cutoffBeta w δ  ≤  R else cutoffBeta w δ  ≤  R)→
      terminalMass w δ R lam e₀  ≤  C*(log w)^6/(w^δ)^2*exp (-c*log w)+w^(-8:ℝ) := by
  obtain ⟨c,C,hc,hC,hshort⟩:=early_length_mass hδ hδ1 hε hεd hSlack
  let W:=upperWeight/lowerWeight (20/ε)
  have hW:0 ≤ W:=by
    have hL:0 < lowerWeight (20/ε):=lowerWeight_pos _
    have hU:0 ≤ upperWeight:=(phi_pos false 1).le.trans (phi_upper false 1 (by norm_num))
    exact div_nonneg hU hL.le
  refine ⟨c,20000000*W*C,hc,by positivity,?_⟩
  filter_upwards [hshort,actual_depth_mass hδ hδ1,empty_not_terminal hδ,
    uniform_shift_budget,eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually_ge_atTop (10:ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (1:ℝ)] with w hshort hdepth hempty hs hw hv hl
  intro R e₀ hRl hRu hroot
  let v:=log w
  let D:=w^δ
  let r₀:=R+shift w
  have hv0:0 < v:=by change 10 ≤ v at hv;linarith
  have hD:0 < D:=rpow_pos_of_pos (zero_lt_one.trans hw) _
  have hv1:1 ≤ v:=by change 10 ≤ v at hv;linarith
  have hrlo:(4/5:ℝ)*D ≤ r₀:=by dsimp [r₀];linarith only [hRl,hs.1]
  have hr0:0 < r₀:=(mul_pos (by norm_num) hD).trans_le hrlo
  have hN:(height w:ℝ) ≤ 9*v:=(A_bounds hv hl).2.2
  have hratio:11*v/r₀ ≤ 14*v/D:=by
    apply (div_le_div_iff₀ hr0 hD).mpr
    have hh:=mul_le_mul_of_nonneg_left hrlo (show 0 ≤ 14*v by positivity)
    nlinarith only [hh,mul_nonneg hv0.le hD.le]
  have hratio2:(11*v/r₀)^2 ≤ (14*v/D)^2:=pow_le_pow_left₀ (by positivity) hratio 2
  have hsmall (n:ℕ) (hn:n < height w):
      (∑I∈terminalAt w δ R lam e₀ n,pathWeight I) ≤ 2000000*W*C*v^5/D^2*exp (-c*v):=by
    by_cases hz:n=0
    · subst n
      rw [hempty R lam e₀ hRl,sum_empty]
      positivity
    · have hn0:0 < n:=Nat.pos_of_ne_zero hz
      have hf:=hshort R e₀ hRl hRu hroot n hn0 hn
      have hnn:(n:ℝ)+1 ≤ 10*v:=by
        have hh:(n:ℝ) ≤ (height w:ℝ):=by exact_mod_cast hn.le
        linarith
      have hNN:4*(height w:ℝ)+1 ≤ 37*v:=by linarith
      calc
        _ ≤  ((n:ℝ)+1)*W*((4*(height w:ℝ)+1)*(11*v/r₀)^2*(20*v))*(C*exp (-c*v)):=hf
        _ ≤ (10*v)*W*((37*v)*(14*v/D)^2*(20*v))*(C*exp (-c*v)):=by gcongr
        _=1450400*W*C*v^5/D^2*exp (-c*v):=by ring
        _ ≤ _:=by gcongr;norm_num
  have hshortSum:(∑n∈range (height w),∑I∈terminalAt w δ R lam e₀ n,pathWeight I) ≤ 
      20000000*W*C*v^6/D^2*exp (-c*v):=by
    calc
      _ ≤ ∑_n∈range (height w),2000000*W*C*v^5/D^2*exp (-c*v):=
        sum_le_sum fun n hn=>hsmall n (mem_range.mp hn)
      _=(height w:ℝ)*(2000000*W*C*v^5/D^2*exp (-c*v)):=by simp
      _ ≤ (10*v)*(2000000*W*C*v^5/D^2*exp (-c*v)):=by gcongr;linarith
      _=_:=by ring
  unfold terminalMass
  rw [Finset.sum_range_succ]
  exact add_le_add hshortSum (hdepth R lam e₀)

/-- Uniform exponential absorption at every fixed polynomial degree. -/
theorem exp_absorbs_pow (k:ℕ) {a:ℝ} (ha:0 < a):
    Tendsto (fun v:ℝ=>v^k*exp (-a*v)) atTop (𝓝 0):=by
  simpa only [div_eq_mul_inv,exp_neg,neg_mul] using
    (isLittleO_pow_exp_pos_mul_atTop k ha).tendsto_div_nhds_zero

/-- Actual Lemma 230's second inequality (1922), in uniform scaled
little-o form for the exact truncated family. Only the same original
strict parameter inequality μλ < δ−δ²/2 is required. -/
theorem actual_truncation_little_o {δ lam:ℝ} (hδ:0 < δ) (hδ1:δ < 1)
    (hSlack:μ*lam < δ-δ^2/2) (η:ℝ) (hη:0 < η) :
    ∀ᶠ w:ℝ in atTop,∀R:ℝ,∀e₀:Bool,
      (4/5:ℝ)*w^δ ≤ R→R ≤ 2*w^δ*(log w)^2→
      (if e₀ then 2*cutoffBeta w δ ≤ R else cutoffBeta w δ ≤ R)→
      terminalMass w δ R lam e₀*(w^δ)^2*(log w)^12 ≤ η := by
  let ε:=min (δ/4) ((δ-δ^2/2-μ*lam)/10)
  have hε:0 < ε:=lt_min (by positivity) (by linarith only [hSlack])
  have hεd:2*ε < δ:=by
    have hh:ε ≤ δ/4:=min_le_left _ _
    linarith
  have hsl:μ*lam+5*ε < δ-δ^2/2:=by
    have hh:ε ≤ (δ-δ^2/2-μ*lam)/10:=min_le_right _ _
    linarith
  obtain ⟨c,C,hc,hC,hbound⟩:=whole_terminal_bound hδ hδ1 hε hεd hsl
  have hlim1: Tendsto (fun v:ℝ=>C*(v^18*exp (-c*v))) atTop (𝓝 0):=by
    simpa using (exp_absorbs_pow 18 hc).const_mul C
  have hlim2:=exp_absorbs_pow 12 (show 0 < 8-2*δ by linarith)
  have hlim:(Tendsto (fun v:ℝ=>C*(v^18*exp (-c*v)) + v^12*exp (-(8-2*δ)*v)) atTop (𝓝 0)):=by
    simpa using hlim1.add hlim2
  filter_upwards [hbound,(hlim.comp tendsto_log_atTop).eventually_lt_const hη,eventually_gt_atTop (1:ℝ)] with w hb hh hw
  intro R e₀ hRl hRu hroot
  let v:=log w
  let D:=w^δ
  have hv:0 < v:=log_pos hw
  have hw0:=zero_lt_one.trans hw
  have hD:0 < D:=rpow_pos_of_pos hw0 _
  have hB:=hb R e₀ hRl hRu hroot
  have hmul:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (sq_nonneg D)) (pow_nonneg hv.le 12)
  have hscalar:((C*v^6/D^2*exp (-c*v)+w^(-8:ℝ))*D^2)*v^12=
      C*(v^18*exp (-c*v))+v^12*exp (-(8-2*δ)*v):=by
    have hpow:w^(-8:ℝ)*D^2=exp (-(8-2*δ)*v):=by
      unfold D v
      rw [rpow_def_of_pos hw0,rpow_def_of_pos hw0,←exp_nat_mul,←exp_add]
      congr 1
      push_cast;ring
    rw [add_mul,hpow]
    field_simp [hD.ne']
  change _ ≤ η
  exact (hmul.trans_eq hscalar).trans hh.le

#print axioms empty_not_terminal
#print axioms whole_terminal_bound
#print axioms exp_absorbs_pow
#print axioms actual_truncation_little_o
end
end DotJac20261227.DayThinTestingTotal230
