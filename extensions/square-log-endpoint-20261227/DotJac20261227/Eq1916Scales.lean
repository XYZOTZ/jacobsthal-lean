import Mathlib
namespace DotJac20261227.Eq1916Scales
open Filter Real
open scoped Topology
noncomputable section

def v (w:ℝ):=Real.log w
def B (w:ℝ):=w/v w
def D (δ w:ℝ):=w^δ
def K (δ w:ℝ):=D δ w*(v w)^2
def N (w:ℝ):=⌈100*v w⌉₊
def S (w:ℝ):=2*(v w)^2

/-- Real paper scales, with a genuinely nonempty second compact band below
the marked window and above the terminal D·v² radius. -/
theorem paper_bands {δ al bl a b c:ℝ} (hδ:0<δ) (hδal:δ<al) (halb:al<bl)
    (hba:bl<a) (hab:a<b) (hbc:b<c) (hc:c<1) :
    ∃T:ℝ,0<T ∧ ∀ᶠ w:ℝ in atTop,
       500 ≤ w ∧ 1 ≤ v w ∧ 1 ≤ D δ w ∧
       K δ w+w^(-8:ℝ)<w^al ∧ w^bl<10*w^a ∧ w^bl ≤ w^c ∧
       w^c ≤ B w ∧ (K δ w+w^(-8:ℝ)) ≤ S w*D δ w ∧
       2+(N w:ℝ)/T<Real.log (w^bl)-Real.log (w^al) ∧
       Real.log 10 ≤ (b-a)*v w := by
  let T:=400/(bl-al)
  have hT:0<T:=div_pos (by norm_num) (sub_pos.mpr halb)
  refine ⟨T,hT,?_⟩
  have ha0:0<al:=hδ.trans hδal
  have hgap:0<al-δ:=sub_pos.mpr hδal
  have hpow:= (isLittleO_log_rpow_rpow_atTop (2:ℝ) hgap).bound (show (0:ℝ)<1/2 by norm_num)
  have hB':0<1-c:=sub_pos.mpr hc
  have hB:= (isLittleO_log_rpow_atTop hB').bound (show (0:ℝ)<1 by norm_num)
  have hW:= (Tendsto.const_mul_atTop (sub_pos.mpr hab) Real.tendsto_log_atTop).eventually_ge_atTop (Real.log 10)
  have hwide':∀ᶠ w:ℝ in atTop, 2+1/T < (bl-al)/2*Real.log w :=
    (Tendsto.const_mul_atTop (show 0<(bl-al)/2 by linarith) Real.tendsto_log_atTop).eventually_gt_atTop _
  filter_upwards [eventually_ge_atTop (500:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ),
    hpow,hB,(tendsto_rpow_atTop ha0).eventually_gt_atTop (2:ℝ),
    hW,hwide'] with w hw hv hpow hB hw2 hW hwide'
  have hw1:1<w:=by linarith
  have hw0:0<w:=zero_lt_one.trans hw1
  have hv0:=Real.log_pos hw1
  have hD:1 ≤ D δ w:=Real.one_le_rpow hw1.le hδ.le
  have hshift:w^(-8:ℝ) ≤ 1:=Real.rpow_le_one_of_one_le_of_nonpos hw1.le (by norm_num)
  have hl:(v w)^2 ≤ 1/2*w^(al-δ):=by
    simpa only [v,Real.rpow_two,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Real.log w)),
      abs_of_pos (Real.rpow_pos_of_pos hw0 _)] using hpow
  have hK:K δ w ≤ 1/2*w^al:=by
    unfold K D
    calc
      _ ≤ w^δ*(1/2*w^(al-δ)):=mul_le_mul_of_nonneg_left hl (Real.rpow_pos_of_pos hw0 _).le
      _ = 1/2*w^al:=by rw [show w^δ*(1/2*w^(al-δ))=1/2*(w^δ*w^(al-δ)) by ring,
        ←Real.rpow_add hw0,show δ+(al-δ)=al by ring]
  have hWb:w^bl ≤ w^a:=Real.rpow_le_rpow_of_exponent_le hw1.le hba.le
  have hWc:w^bl ≤ w^c:=Real.rpow_le_rpow_of_exponent_le hw1.le (hba.trans (hab.trans hbc)).le
  have hL:Real.log w ≤ w^(1-c):=by
    simpa only [Real.norm_eq_abs,abs_of_pos hv0,abs_of_pos (Real.rpow_pos_of_pos hw0 _),one_mul] using hB
  have hB2:w^c ≤ B w:=by
    unfold B v
    apply (le_div_iff₀ hv0).mpr
    exact (mul_le_mul_of_nonneg_left hL (Real.rpow_pos_of_pos hw0 _).le).trans_eq
      (by rw [←Real.rpow_add hw0,show c+(1-c)=1 by ring,Real.rpow_one])
  have hS:K δ w+w^(-8:ℝ) ≤ S w*D δ w:=by
    unfold K S v at *
    nlinarith [mul_nonneg (sub_nonneg.mpr hD) (sq_nonneg (Real.log w))]
  have hN:(N w:ℝ)<100*Real.log w+1:=Nat.ceil_lt_add_one (by positivity)
  have hTa: T*((bl-al)/4)=100:=by dsimp [T]; field_simp [sub_ne_zero.mpr halb.ne'];ring
  have hND:(N w:ℝ)/T < (bl-al)/4*Real.log w+1/T:=by
    apply (div_lt_iff₀ hT).mpr
    calc
      _ < 100*Real.log w+1 := hN
      _ = _ := by
        rw [add_mul,div_mul_cancel₀ _ hT.ne']
        have he:T*((bl-al)/4)*Real.log w=((bl-al)/4*Real.log w)*T:=by ring
        rw [hTa] at he
        linarith
  have hWide:2+(N w:ℝ)/T<Real.log (w^bl)-Real.log (w^al):=by
    rw [Real.log_rpow hw0,Real.log_rpow hw0]
    nlinarith only [hND,hwide',mul_nonneg (sub_nonneg.mpr halb.le) hv0.le]
  exact ⟨hw,hv,hD,by linarith,by linarith [Real.rpow_pos_of_pos hw0 a],
    hWc,hB2,hS,hWide,hW⟩

/-- Pay the finite length factors and the original exp(101/w) transfer
without increasing the power of D/B. -/
theorem absorb_log_power {κ:ℝ} (hκ:0<κ) (m:ℕ) (C:ℝ) (hC:0 ≤ C) :
    ∀ᶠ w:ℝ in atTop,C*(Real.log w)^m*w^(-κ) ≤ w^(-κ/2) := by
  let eps:=1/(C+1)
  have heps:0<eps:=by dsimp [eps]; positivity
  have h:= (isLittleO_log_rpow_rpow_atTop (m:ℝ) (show 0<κ/2 by linarith)).bound heps
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with w hh hw
  have hw0:0<w:=zero_lt_one.trans hw
  have hlog:=Real.log_pos hw
  have hL:(Real.log w)^m ≤ eps*w^(κ/2):=by
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hlog.le _),
      abs_of_pos (Real.rpow_pos_of_pos hw0 _)] using hh
  have hCe:C*eps ≤ 1:=by dsimp [eps]; field_simp; linarith
  calc
    _ ≤ C*(eps*w^(κ/2))*w^(-κ):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL hC) (Real.rpow_pos_of_pos hw0 _).le
    _ = (C*eps)*(w^(κ/2)*w^(-κ)):=by ring
    _ = (C*eps)*w^(-κ/2):=by rw [←Real.rpow_add hw0,show κ/2 + -κ = -κ/2 by ring]
    _ ≤ _:=by simpa using mul_le_mul_of_nonneg_right hCe (Real.rpow_pos_of_pos hw0 (-κ/2)).le
end
end DotJac20261227.Eq1916Scales







