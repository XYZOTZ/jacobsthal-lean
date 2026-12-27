import DotJac20261227.StopActualSubsegment177

open Filter
open scoped Topology
namespace DotJac20261227.MorningStopScales177
open StopLiftClasses177
noncomputable section

def cs (w δ : ℝ) : ℝ := w^δ*(Real.log w)^4

def meshCount (w c : ℝ) : ℕ := ⌈w^(2*c+10)⌉₊

/-- Quantified subpower margin for the actual source Cs=w^δ(log w)^4. -/
theorem eventual_cs_margin {δ α : ℝ} (hd : 0≤δ) (h : δ<α) :
    ∀ᶠ w : ℝ in atTop, 100000*(cs w δ+40) ≤ w^α := by
  let t := (α-δ)/4
  have ht : 0<t := by dsimp [t]; linarith
  filter_upwards [eventually_ge_atTop (1:ℝ),
    SieveScale177.log_sq_add_two_eventually ht,
    (tendsto_rpow_atTop (show 0<2*t by positivity)).eventually_ge_atTop (4100000:ℝ)]
    with w hw hlog hrem
  have hw' : 0<w := by linarith
  have hlog2 : (Real.log w)^2 ≤ w^t := by linarith
  have hl4 : (Real.log w)^4 ≤ w^(2*t) := by
    rw [show (2:ℝ)*t=t+t by ring,Real.rpow_add hw']
    nlinarith [mul_self_le_mul_self (sq_nonneg (Real.log w)) hlog2]
  have hcs : cs w δ ≤ w^(δ+2*t) := by
    rw [Real.rpow_add hw']; exact mul_le_mul_of_nonneg_left hl4 (Real.rpow_nonneg hw'.le _)
  have hbase : 1 ≤ w^(δ+2*t) := Real.one_le_rpow hw (by positivity)
  have hex : α=(δ+2*t)+2*t := by dsimp [t]; ring
  rw [hex,Real.rpow_add hw']
  nlinarith only [hcs,hbase,mul_le_mul_of_nonneg_left hrem (by linarith : 0≤w^(δ+2*t))]

/-- Exact geometry of an original logarithmic bin. -/
theorem bin_geometry {w x b : ℝ} (hw : 1000 ≤ w) (hx : 0<x) (hb : 0<b)
    (hlo : 1/(2*w^20) ≤ Real.log b-Real.log x)
    (hhi : Real.log b-Real.log x ≤ 1/w^20)
    (hxlog : 1≤Real.log x) :
    x/(2*w^20) ≤ b-x ∧ b ≤ (101/100:ℝ)*x ∧
      Real.log b≤(1+1/1000:ℝ)*Real.log x := by
  have hw' : 1≤w := by linarith
  have hw20 : 1000≤w^20 := hw.trans (le_self_pow₀ hw' (by norm_num))
  have hdx := Real.log_le_sub_one_of_pos (div_pos hb hx)
  rw [Real.log_div hb.ne' hx.ne'] at hdx
  have hratio : 1/(2*w^20)+1≤b/x := by linarith
  have hl := (le_div_iff₀ hx).mp hratio
  have hgeom : x/(2*w^20)≤b-x := by rw [div_eq_mul_inv] at *; nlinarith only [hl]
  have hu : Real.log b-Real.log x ≤ 1/1000 :=
    hhi.trans (one_div_le_one_div_of_le (by norm_num) hw20)
  have hdx' := Real.log_le_sub_one_of_pos (show 0<(100:ℝ)/101 by norm_num)
  have ht : (100:ℝ)/101 = ((101:ℝ)/100)⁻¹ := by norm_num
  rw [ht,Real.log_inv] at hdx'
  have hl101 : (1:ℝ)/1000 ≤ Real.log (101/100:ℝ) := by linarith
  have hlogb : Real.log b≤Real.log ((101/100:ℝ)*x) := by
    rw [Real.log_mul (by norm_num) hx.ne']; linarith
  exact ⟨hgeom,(Real.log_le_log_iff hb (by positivity)).mp hlogb,by nlinarith⟩

/-- The tiny subsegment width absorbs the actual record numerator, even for Q=1. -/
theorem qualifications {w c Q A Y x b : ℝ} (hw : 1000≤w) (hc : 0≤c)
    (hQ : 1≤Q) (hQmax : Q≤w^c) (hY : 0<Y) (hA : |A|≤Y*w^(c+2))
    (hx : 0<x) (hxb : x≤b) (hb : b≤2*x) :
    Q+|A|/Y ≤ 2*w^(c+2) ∧
    (Q+|A|/Y)*(((b-x)/(meshCount w c:ℝ))/x) ≤ Q/4000 := by
  have hw1 : 1≤w := by linarith
  have hw0 : 0<w := by linarith
  have hQ2 : Q≤w^(c+2) := hQmax.trans (Real.rpow_le_rpow_of_exponent_le hw1 (by linarith))
  have hAY : |A|/Y≤w^(c+2) := (div_le_iff₀ hY).mpr (by linarith only [hA,mul_comm Y (w^(c+2))])
  have hcmax : Q+|A|/Y≤2*w^(c+2) := by linarith
  have hk : w^(2*c+10)≤(meshCount w c:ℝ) := Nat.le_ceil _
  have hkpos : 0<(meshCount w c:ℝ) := (Real.rpow_pos_of_pos hw0 _).trans_le hk
  have hW : (8000:ℝ)≤w^(c+8) := by
    have h2 : w^2 ≤ w^(c+8) := by
      rw [←Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hw1 (by linarith)
    exact (by nlinarith only [hw,sq_nonneg (w-1000)] : (8000:ℝ) ≤ w^2).trans h2
  have hxk : 8000*w^(c+2)≤(meshCount w c:ℝ) := by
    calc
      _ ≤ w^(c+8)*w^(c+2) := mul_le_mul_of_nonneg_right hW (Real.rpow_nonneg hw0.le _)
      _ = w^(2*c+10) := by rw [←Real.rpow_add hw0]; congr 1; ring
      _ ≤ _ := hk
  have hrel : ((b-x)/(meshCount w c:ℝ))/x ≤ 1/(meshCount w c:ℝ) := by
    apply (div_le_iff₀ hx).mpr
    rw [one_div,mul_comm]; simpa only [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_right (by linarith : b-x≤x) (inv_nonneg.mpr hkpos.le)
  have hcoeff0 : 0≤Q+|A|/Y := add_nonneg (by linarith) (div_nonneg (abs_nonneg _) hY.le)
  refine ⟨hcmax,?_⟩
  calc
    _ ≤ (2*w^(c+2))*(1/(meshCount w c:ℝ)) := mul_le_mul hcmax hrel (div_nonneg (div_nonneg (sub_nonneg.mpr hxb) hkpos.le) hx.le) (by positivity)
    _ ≤ (1:ℝ)/4000 := by
      rw [mul_one_div]; apply (div_le_iff₀ hkpos).mpr; linarith only [hxk]
    _ ≤ _ := by linarith

theorem mesh_log_cost {w c x b : ℝ} {Q : ℕ} (hw : 1000≤w) (hc : 0≤c)
    (hQ : 0<Q) (hQmax : (Q:ℝ)≤w^c) (hx : 0<x) (hb : b≤2*x)
    (hlen : x/(2*w^20) ≤ b-x) :
    Real.log ((Q*radical Q:ℕ):ℝ)+Real.log (b/((b-x)/(meshCount w c:ℝ))) ≤
      (4*c+31)*Real.log w := by
  have hw1 : 1≤w := by linarith
  have hw0 : 0<w := by linarith
  have h20 : 0<2*w^20 := by positivity
  have hpos : 0<b-x := (div_pos hx h20).trans_le hlen
  have hb0 : 0<b := by linarith
  have hqx : (0:ℝ)<Q := by exact_mod_cast hQ
  have hrad : radical Q ≤ Q := Nat.le_of_dvd hQ (radical_dvd Q)
  have hrad' : (radical Q:ℝ) ≤ (Q:ℝ) := by exact_mod_cast hrad
  have hr0 : (0:ℝ)<radical Q := by exact_mod_cast radical_pos Q
  have hQlog : Real.log (Q:ℝ) ≤ c*Real.log w := by
    simpa only [Real.log_rpow hw0] using Real.log_le_log hqx hQmax
  have hrlog := Real.log_le_log hr0 hrad'
  have hklo : w^(2*c+10)≤(meshCount w c:ℝ) := Nat.le_ceil _
  have hk0 : 0<(meshCount w c:ℝ) := (Real.rpow_pos_of_pos hw0 _).trans_le hklo
  have hk1 : 1≤w^(2*c+10) := Real.one_le_rpow hw1 (by linarith)
  have hk2 : (meshCount w c:ℝ) ≤ 2*w^(2*c+10) := by
    have hh := Nat.ceil_lt_add_one (Real.rpow_nonneg hw0.le (2*c+10))
    change (⌈w^(2*c+10)⌉₊:ℝ) ≤ _
    linarith
  have hbr : b/(b-x)≤4*w^20 := by
    apply (div_le_iff₀ hpos).mpr
    have hl := (div_le_iff₀ h20).mp hlen
    linarith only [hb,hl,show 4*w^20*(b-x)=2*((b-x)*(2*w^20)) by ring]
  have hdiv : b/((b-x)/(meshCount w c:ℝ)) ≤ 8*w^(2*c+30) := by
    calc
      _ = b/(b-x)*(meshCount w c:ℝ) := by field_simp [hpos.ne',hk0.ne']
      _ ≤ (4*w^20)*(2*w^(2*c+10)) := mul_le_mul hbr hk2 hk0.le (by positivity)
      _ = 8*w^(2*c+30) := by
        have he : w^(20:ℝ)=w^(20:ℕ) := Real.rpow_natCast w 20
        rw [show 2*c+30=(20:ℝ)+(2*c+10) by ring,Real.rpow_add hw0 (20:ℝ) (2*c+10),he]
        ring
  have hlog := Real.log_le_log (div_pos hb0 (div_pos hpos hk0)) hdiv
  have h8 : Real.log 8 ≤ Real.log w := Real.log_le_log (by norm_num) (by linarith)
  rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hw0 _).ne',Real.log_rpow hw0] at hlog
  rw [Nat.cast_mul, Real.log_mul hqx.ne' hr0.ne']
  linarith only [hQlog,hrlog,hlog,h8]

/-- The one remembered genuine p controls both real endpoints, with the
slack in (1915) absorbing the log-length and the (1891) tracking error. -/
theorem J_endpoints {x b p P Y q v l R g : ℝ}
    (hx : 0<x) (hxp : x≤p) (hpb : p≤b) (hY : 0<Y) (hq : 0<q) (hP : 0<P)
    (hv : 1≤v) (hl : |g|+6≤l/100)
    (hPwlo : v*l≤Real.log P) (hPwhi : Real.log P≤v*l+1)
    (hlen : Real.log b-Real.log x≤1)
    (hRlo : (206/100:ℝ)*l≤R) (hRhi : R≤(216/100:ℝ)*l)
    (htrack : |Real.log (Y/(p*q))-v*(R-g)|≤v) :
    P^2≤Y/(b*q) ∧ Y/(x*q)≤P^(218/100:ℝ) := by
  have hp := hx.trans_le hxp
  have hb := hp.trans_le hpb
  have hX := Real.log_le_log hx hxp
  have hB := Real.log_le_log hp hpb
  have hQ : 0<x*q := mul_pos hx hq
  have hBq : 0<b*q := mul_pos hb hq
  have hpq : 0<p*q := mul_pos hp hq
  have htp := abs_le.mp htrack
  have hag := le_abs_self g
  have hng := neg_le_abs g
  have hlg := mul_le_mul_of_nonneg_left hl (by linarith : 0≤v)
  have hp1 := mul_le_mul_of_nonneg_left hag (by linarith : 0≤v)
  have hn1 := mul_le_mul_of_nonneg_left hng (by linarith : 0≤v)
  have hR1 := mul_le_mul_of_nonneg_left hRlo (by linarith : 0≤v)
  have hR2 := mul_le_mul_of_nonneg_left hRhi (by linarith : 0≤v)
  have hl0 : 0≤l := by linarith [abs_nonneg g]
  have hvl := mul_nonneg (by linarith : 0≤v) hl0
  rw [Real.log_div hY.ne' hpq.ne',Real.log_mul hp.ne' hq.ne'] at htp
  constructor
  · apply (Real.log_le_log_iff (sq_pos_of_pos hP) (div_pos hY hBq)).mp
    rw [Real.log_pow,Real.log_div hY.ne' hBq.ne',Real.log_mul hb.ne' hq.ne']
    push_cast
    nlinarith only [htp.1,hlg,hp1,hR1,hPwhi,hlen,hX,hv,hvl]
  · apply (Real.log_le_log_iff (div_pos hY hQ) (Real.rpow_pos_of_pos hP _)).mp
    rw [Real.log_rpow hP,Real.log_div hY.ne' hQ.ne',Real.log_mul hx.ne' hq.ne']
    nlinarith only [htp.2,hlg,hn1,hR2,hPwlo,hlen,hB,hv,hvl]

#print axioms mesh_log_cost
#print axioms J_endpoints
theorem eventual_record_mesh {δ α₁ α₂ α₃ : ℝ}
    (hd : 0≤δ) (hd1 : δ<α₁) (h12 : α₁≤α₂) (h23 : α₂<α₃) :
    ∀ᶠ w : ℝ in atTop, ∀ (P Q Y : ℕ) (A : ℤ) (x b : ℝ),
      let c := cs w δ
      let k := meshCount w c
      let h := (b-x)/(k:ℝ)
      0<Q → 0<Y → 0<x → 0<b → 0<P →
      Real.log w*w^α₁≤Real.log (P:ℝ) →
      Real.log (P:ℝ) ≤ 2*(Real.log w*w^α₂) →
      Real.log w*w^α₃≤Real.log x →
      1/(2*w^20) ≤ Real.log b-Real.log x →
      Real.log b-Real.log x ≤ 1/w^20 →
      (Q:ℝ)≤w^c → |(A:ℝ)|≤(Y:ℝ)*w^(c+2) →
      0<h ∧ (P:ℝ)≤x ∧ b≤(101/100:ℝ)*x ∧ Q<P ∧
      (Q:ℝ)+|(A:ℝ)|/(Y:ℝ)≤(P:ℝ)^((1:ℝ)/200) ∧
      ((Q:ℝ)+|(A:ℝ)|/(Y:ℝ))*(h/x)≤(Q:ℝ)/4000 ∧
      8000<(P:ℝ)^((1:ℝ)/200) ∧
      Real.log (P:ℝ)≤Real.log w*w^(α₂+(α₃-α₂)/4) ∧
      Real.log ((Q*radical Q:ℕ):ℝ)+Real.log (b/h)≤
        1*Real.log w*w^(α₂+(α₃-α₂)/4) ∧
      Real.log b≤(1+1/1000:ℝ)*Real.log x := by
  let η := (α₃-α₂)/4
  have hη : 0<η := by dsimp [η]; linarith
  filter_upwards [eventually_ge_atTop (10000:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ), eventual_cs_margin hd hd1,
    (tendsto_rpow_atTop hη).eventually_ge_atTop (2:ℝ)] with w hw hv hbudget hsep
  intro P Q Y A x b
  dsimp only
  intro hQ hY hx hb hP hPl hPu hX hL hH hQm hAm
  let c := cs w δ
  let k := meshCount w c
  have hw1 : 1≤w := by linarith
  have hw0 : 0<w := by linarith
  have hv0 : 0≤Real.log w := by linarith
  have hc : 0≤c := by dsimp [c,cs]; positivity
  have hQ1 : (1:ℝ)≤Q := by exact_mod_cast hQ
  have hY0 : (0:ℝ)<Y := by exact_mod_cast hY
  have hP0 : (0:ℝ)<P := by exact_mod_cast hP
  have hα3 : 0≤α₃ := by linarith
  have hwα3 := Real.one_le_rpow hw1 hα3
  have hxlog : 1≤Real.log x :=
    (one_le_mul_of_one_le_of_one_le hv hwα3).trans hX
  obtain ⟨hgeom,hnear,hlog⟩ := bin_geometry (by linarith : 1000≤w) hx hb hL hH hxlog
  have hblen : 0<b-x := (by positivity : 0<x/(2*w^20)).trans_le hgeom
  have hb2 : b≤2*x := by linarith
  obtain ⟨hcoeff,hthin⟩ := qualifications (by linarith : 1000≤w) hc hQ1 hQm hY0 hAm hx
    (by linarith : x≤b) hb2
  have hk : 0<(k:ℝ) := (Real.rpow_pos_of_pos hw0 _).trans_le (Nat.le_ceil _)
  have hcost := mesh_log_cost (by linarith : 1000≤w) hc hQ hQm hx hb2 hgeom
  have hbgt : 100000*(c+40)≤w^α₁ := hbudget
  have hcoeffP : 2*w^(c+2)≤(P:ℝ)^((1:ℝ)/200) := by
    apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hP0 _)).mp
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hw0 _).ne',Real.log_rpow hw0,
      Real.log_rpow hP0]
    have h2log := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2≤w)
    have hmult := mul_le_mul_of_nonneg_left hbgt hv0
    nlinarith only [hPl,hmult,h2log,hv0,mul_nonneg hc hv0]
  have hsmall : (8000:ℝ)<2*w^(c+2) := by
    have hpow := Real.rpow_le_rpow_of_exponent_le hw1 (show (1:ℝ)≤c+2 by linarith)
    rw [Real.rpow_one] at hpow
    linarith
  have hQlow : Q<P := by
    have hpone : (1:ℝ)<P := (Real.log_pos_iff hP0.le).mp (by
      have hm := mul_le_mul_of_nonneg_left hbgt hv0
      nlinarith only [hPl,hm,hv,mul_nonneg hc hv0])
    have hlt := Real.rpow_lt_rpow_of_exponent_lt hpone (by norm_num : (1:ℝ)/200<1)
    rw [Real.rpow_one] at hlt
    have hqcoef : (Q:ℝ)≤(Q:ℝ)+|(A:ℝ)|/(Y:ℝ) := le_add_of_nonneg_right (div_nonneg (abs_nonneg _) hY0.le)
    exact_mod_cast (hqcoef.trans (hcoeff.trans hcoeffP)).trans_lt hlt
  have hgap : 2*w^α₂≤w^(α₂+η) := by
    rw [Real.rpow_add hw0]
    nlinarith only [mul_le_mul_of_nonneg_right hsep (Real.rpow_nonneg hw0.le α₂)]
  have hPu' : Real.log (P:ℝ)≤Real.log w*w^(α₂+η) := by
    nlinarith only [hPu,mul_le_mul_of_nonneg_left hgap hv0]
  have ha3' : α₂+η≤α₃ := by dsimp [η]; linarith
  have hPx : (P:ℝ)≤x := (Real.log_le_log_iff hP0 hx).mp
    (hPu'.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw1 ha3') hv0).trans hX))
  have hcost4 : 4*c+31 ≤ w^(α₂+η) := by
    calc
      _ ≤ w^α₁ := by linarith only [hbgt,hc]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hw1 (by linarith)
  refine ⟨div_pos hblen hk,hPx,hnear,hQlow,hcoeff.trans hcoeffP,hthin,
    hsmall.trans_le hcoeffP,hPu',?_,hlog⟩
  simpa only [one_mul,mul_comm] using hcost.trans (mul_le_mul_of_nonneg_right hcost4 hv0)

#print axioms eventual_record_mesh
theorem eventual_tagged_bin {lam α₁ α₂ : ℝ} (h₁ : 0<α₁) (h₂ : α₁≤α₂) :
    ∀ᶠ w : ℝ in atTop, ∀ (l P : ℝ),
      w^α₁≤l → l≤w^α₂ → Real.log w*l≤Real.log P →
      Real.log P≤Real.log w*l+1/w^20 →
      |lam*Real.log w|+6≤l/100 ∧
      Real.log w*w^α₁≤Real.log P ∧
      Real.log P≤2*(Real.log w*w^α₂) ∧ Real.log P≤Real.log w*l+1 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (200*(|lam|+6)),
    SieveScale177.log_sq_add_two_eventually h₁] with w hw hv hsq
  intro l P hlo hhi hpl hpu
  have hv1 : 1≤Real.log w := by linarith [abs_nonneg lam]
  have hv0 : 0≤Real.log w := by linarith
  have hξ : 1/w^20≤1 := by simpa only [one_div_one] using
    one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (one_le_pow₀ hw (n:=20))
  have ht1 := mul_le_mul_of_nonneg_right hv hv0
  have hw2 := Real.one_le_rpow hw (show 0≤α₂ by linarith)
  have hv2 := one_le_mul_of_one_le_of_one_le hv1 hw2
  have h1 := mul_le_mul_of_nonneg_left hlo hv0
  have h2 := mul_le_mul_of_nonneg_left hhi hv0
  rw [abs_mul,abs_of_nonneg hv0]
  exact ⟨by nlinarith only [ht1,hlo,hsq,hv1],h1.trans hpl,by linarith,by linarith⟩

#print axioms eventual_tagged_bin

#print axioms eventual_cs_margin
#print axioms bin_geometry
#print axioms qualifications
end
end DotJac20261227.MorningStopScales177