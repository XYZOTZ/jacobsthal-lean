import DotJac20261227.DayStopPolicy177

open Finset Real Filter
open scoped BigOperators Topology
namespace DotJac20261227.CloudRecordCross177
open DotJac20261227.MorningStopTrace177 DotJac20261227.MorningStopCertifiedPath177
open DotJac20261227.MorningStopScales177
noncomputable section
open Classical
set_option maxHeartbeats 1000000

def cross (f g:Fraction):ℤ:=f.1*(g.2:ℤ)-g.1*(f.2:ℤ)
def reduced (f:Fraction):Prop:=0<f.2 ∧ f.1.natAbs.Coprime f.2

/-- Two reduced fractions of positive denominator have vanishing
cross-product difference only when they are the same fraction. -/
theorem cross_ne_zero {f g:Fraction} (hf:reduced f) (hg:reduced g) (hne:f≠g) :
    cross f g≠0 := by
  intro hz
  have hz' : f.1*(g.2:ℤ)=g.1*(f.2:ℤ):=sub_eq_zero.mp hz
  have hn := congrArg Int.natAbs hz'
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at hn
  have hfg : f.2∣g.2 := hf.2.symm.dvd_of_dvd_mul_left (by rw [hn]; exact dvd_mul_left _ _)
  have hgf : g.2∣f.2 := hg.2.symm.dvd_of_dvd_mul_left (by rw [←hn]; exact dvd_mul_left _ _)
  have hden : f.2=g.2:=Nat.dvd_antisymm hfg hgf
  have hnum : f.1=g.1:=by
    rw [hden] at hz'
    exact mul_right_cancel₀ (show (g.2:ℤ)≠0 by exact_mod_cast hg.1.ne') hz'
  exact hne (Prod.ext hnum hden)

/-- If an integer residue agrees with both fractions, the prime divides
the actual nonzero cross difference, not a free symbolic parameter. -/
theorem cross_dvd {A:ℕ→ℤ} {f g:Fraction} {p:ℕ}
    (hf:agrees A f p) (hg:agrees A g p) : (p:ℤ)∣cross f g := by
  have h1:(p:ℤ)∣((f.2:ℤ)*A p-f.1)*(g.2:ℤ):=dvd_mul_of_dvd_left hf _
  have h2:(p:ℤ)∣((g.2:ℤ)*A p-g.1)*(f.2:ℤ):=dvd_mul_of_dvd_left hg _
  convert dvd_sub h2 h1 using 1
  unfold cross
  ring

def both (B:Finset ℕ) (A:ℕ→ℤ) (f g:Fraction):Finset ℕ:=
  B.filter (fun p=>agrees A f p ∧ agrees A g p)

/-- Product of every simultaneously conforming prime divides the true
cross difference. This gives a rigorous, finite bound even when p is
not in a long asymptotic range. -/
theorem both_product_dvd (B:Finset ℕ) (A:ℕ→ℤ) (f g:Fraction)
    (hpr:∀ p∈B,p.Prime) :
    (∏ p∈both B A f g,p) ∣ (cross f g).natAbs := by
  apply Finset.prod_primes_dvd
  · intro p hp
    exact Nat.prime_iff.mp (hpr p (mem_filter.mp hp).1)
  · intro p hp
    obtain ⟨_,hf,hg⟩:=mem_filter.mp hp
    obtain ⟨k,hk⟩:=cross_dvd hf hg
    exact ⟨k.natAbs,by simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs hk⟩

/-- An upper bound on the *actual common prime count* expressed in terms
of the actual reduced fractions. No prime distribution estimate enters. -/
theorem both_count_log (B:Finset ℕ) (A:ℕ→ℤ) {f g:Fraction}
    (hpr:∀ p∈B,p.Prime) (hf:reduced f) (hg:reduced g) (hne:f≠g) :
    ((both B A f g).card:ℝ)*log 2≤log ((cross f g).natAbs:ℝ) := by
  let S:=both B A f g
  have hpos:0<(cross f g).natAbs:=Int.natAbs_pos.mpr (cross_ne_zero hf hg hne)
  have hpow:2^S.card≤∏ p∈S,p:=by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod (fun p hp=>(hpr p (mem_filter.mp hp).1).two_le)
  have hd:=Nat.le_of_dvd hpos (both_product_dvd B A f g hpr)
  have hreal:(2:ℝ)^S.card≤((cross f g).natAbs:ℝ):=by exact_mod_cast hpow.trans hd
  have hlog:=log_le_log (by positivity : 0<(2:ℝ)^S.card) hreal
  simpa only [Real.log_pow] using hlog

theorem log_two_half : (1/2:ℝ)≤log 2 := by
  have h:=log_le_sub_one_of_pos (show 0<(1/2:ℝ) by norm_num)
  rw [log_div (by norm_num : (1:ℝ)≠0) (by norm_num : (2:ℝ)≠0),log_one,zero_sub] at h
  linarith

/-- Simple explicit 8w intersection bound, ample for the w^135 union
bound in §177.4. The real height control is the only analytic input. -/
theorem both_count_le (B:Finset ℕ) (A:ℕ→ℤ) {f g:Fraction} {w:ℝ}
    (hpr:∀ p∈B,p.Prime) (hf:reduced f) (hg:reduced g) (hne:f≠g)
    (hheight:((cross f g).natAbs:ℝ)≤exp (4*w)) :
    ((both B A f g).card:ℝ)≤8*w := by
  have hpos:0<((cross f g).natAbs:ℝ):=by exact_mod_cast Int.natAbs_pos.mpr (cross_ne_zero hf hg hne)
  have hL:=both_count_log B A hpr hf hg hne
  have hU:=log_le_log hpos hheight
  rw [log_exp] at hU
  nlinarith only [hL,hU,mul_le_mul_of_nonneg_left log_two_half (Nat.cast_nonneg ((both B A f g).card))]

/-- Both candidate-table entries and actual stored records obey the same
true cross-difference height envelope. -/
theorem admissible_cross_height {w c:ℝ} {Y:ℕ} {f g:Fraction}
    (hf:admissible w c Y f) (hg:admissible w c Y g) (hw:0<w)
    (hY:(Y:ℝ)≤exp (3*w)) (hgrowth:log 2+(2*c+2)*log w≤w) :
    ((cross f g).natAbs:ℝ)≤exp (4*w) := by
  have hD:0≤w^c:=(rpow_pos_of_pos hw c).le
  have hNum:0≤(Y:ℝ)*w^(c+2):=by positivity
  have h1:|(f.1:ℝ)*(g.2:ℝ)|≤((Y:ℝ)*w^(c+2))*w^c:=by
    simp only [abs_mul,abs_of_nonneg (show 0≤(g.2:ℝ) from Nat.cast_nonneg _)]
    exact mul_le_mul hf.2.2.2 hg.2.2.1 (Nat.cast_nonneg _) hNum
  have h2:|(g.1:ℝ)*(f.2:ℝ)|≤((Y:ℝ)*w^(c+2))*w^c:=by
    simp only [abs_mul,abs_of_nonneg (show 0≤(f.2:ℝ) from Nat.cast_nonneg _)]
    exact mul_le_mul hg.2.2.2 hf.2.2.1 (Nat.cast_nonneg _) hNum
  have hcross:((cross f g).natAbs:ℝ)=|(f.1:ℝ)*(g.2:ℝ)-(g.1:ℝ)*(f.2:ℝ)|:=by
    rw [Nat.cast_natAbs,Int.cast_abs]
    unfold cross
    push_cast
    rfl
  rw [hcross]
  calc
    _≤|(f.1:ℝ)*(g.2:ℝ)|+|(g.1:ℝ)*(f.2:ℝ)|:=abs_sub _ _
    _≤2*(Y:ℝ)*w^(2*c+2):=by
      rw [show 2*c+2=(c+2)+c by ring,rpow_add hw]
      linarith only [h1,h2]
    _≤2*exp (3*w)*w^(2*c+2):=by gcongr
    _=exp (log 2+3*w+(2*c+2)*log w):=by
      rw [rpow_def_of_pos hw,exp_add,exp_add,exp_log (by norm_num : (0:ℝ)<2)]
      congr 1
      ring
    _≤exp (4*w):=exp_le_exp.mpr (by linarith only [hgrowth])

/-- Uniform (real) height condition needed in §177.4. Here C_s is the
original Dv⁴, not a smaller independent bound. -/
theorem eventual_original_cross_height {δ:ℝ} (hδ:δ<1) :
    ∀ᶠ w:ℝ in atTop,log 2+(2*cs w δ+2)*log w≤w := by
  have h5:=(isLittleO_log_rpow_rpow_atTop (5:ℝ) (sub_pos.mpr hδ)).bound (by norm_num : (0:ℝ)<1/8)
  have h1:=(isLittleO_log_rpow_rpow_atTop (1:ℝ) (by norm_num : (0:ℝ)<1)).bound (by norm_num : (0:ℝ)<1/8)
  filter_upwards [h5,h1,eventually_ge_atTop (max 2 (4*log 2))] with w h5w h1w hw
  have hw1:1≤w:=by linarith [le_max_left 2 (4*log 2)]
  have hw0:0<w:=by linarith
  have hv:0≤log w:=log_nonneg hw1
  have hv5:(log w)^5≤(1/8:ℝ)*w^(1-δ):=by
    simpa only [show (5:ℝ)=((5:ℕ):ℝ) by norm_num,rpow_natCast,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hv 5),abs_of_pos (rpow_pos_of_pos hw0 _)] using h5w
  have hm:=mul_le_mul_of_nonneg_left hv5 (rpow_pos_of_pos hw0 δ).le
  have hm':w^δ*(log w)^5≤w/8:=by
    calc
      _≤w^δ*((1/8:ℝ)*w^(1-δ)):=hm
      _=(1/8:ℝ)*(w^δ*w^(1-δ)):=by ring
      _=w/8:=by rw [←rpow_add hw0,show δ+(1-δ)=1 by ring,rpow_one];ring
  have hv1:log w≤(1/8:ℝ)*w:=by
    simpa only [rpow_one,Real.norm_eq_abs,abs_of_nonneg hv,abs_of_pos hw0] using h1w
  have hlog:log 2≤w/4:=by linarith [le_max_right 2 (4*log 2)]
  unfold cs
  calc
    _=log 2+2*(w^δ*(log w)^5)+2*log w:=by ring
    _≤w/4+2*(w/8)+2*(w/8):=by linarith only [hm',hv1,hlog]
    _≤w:=by linarith

#print axioms cross_ne_zero
#print axioms cross_dvd
#print axioms both_product_dvd
#print axioms both_count_log
#print axioms log_two_half
#print axioms both_count_le
#print axioms admissible_cross_height
#print axioms eventual_original_cross_height
end
end DotJac20261227.CloudRecordCross177
