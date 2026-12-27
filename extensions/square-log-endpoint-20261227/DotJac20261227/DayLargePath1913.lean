import DotJac20261227.DayLowPathGeometry1913

open Real Finset Filter
open scoped BigOperators Topology
namespace DotJac20261227.DayLargePath1913
open DotJac20261227.DayLowPathGeometry1913
noncomputable section

/-- The logarithmic loss per genuine step is at most 1, since
exp(-1)<.48. This elementary slack suffices for a uniform positive c. -/
theorem exp_le_retention : exp (-1:ℝ)≤48/100 := by
  have h' : (25/12:ℝ)≤ exp 1 := by
    have h₂ := Real.add_one_lt_exp (show (1/2:ℝ)≠0 by norm_num)
    have hprod := mul_self_lt_mul_self (show 0≤ (1/2:ℝ)+1 by norm_num) h₂
    rw [←Real.exp_add] at hprod
    norm_num at hprod
    linarith
  rw [Real.exp_neg]
  rw [inv_eq_one_div,div_le_iff₀ (exp_pos 1)]
  linarith only [h']

/-- Core quantitative geometry of (172.4), with the source scales
displayed exactly. At least c*v labels precede the first small label. -/
theorem many_large {δ α : ℝ} (hδ : 0< δ) (hδα : δ< α) (hα : α<1) :
    ∃ c : ℝ,0< c ∧ ∀ᶠ w : ℝ in atTop, ∀ (n : ℕ) (R x : ℕ→ℝ),
      let v := log w
      let B := w/v
      let K := w^δ*v^2
      let Γ := 1/w^10
      (n:ℝ)≤101*v → B≤ R 0 → R n≤ K → Antitone x →
      (∀ j< n,R (j+1)=R j-(x j-Γ)) →
      (∀ j< n,(48/100:ℝ)*R j≤ R (j+1)) →
      (∀ j< n,(999/1000:ℝ)*(x j-Γ)≤ R (j+1)) →
      ∃ k< n,c*v≤(k:ℝ) ∧ ∀ j< k,w^α≤ x j := by
  let c := (1-α)/4
  have hc : 0< c := by dsimp [c]; linarith
  refine ⟨c,hc,?_⟩
  have ha := isLittleO_log_rpow_rpow_atTop (2:ℝ) (show 0< α-δ by linarith)
  have hb := isLittleO_log_rpow_rpow_atTop (2:ℝ) (show 0<1-c-α by dsimp [c]; linarith)
  filter_upwards [eventually_ge_atTop (2:ℝ),
    tendsto_log_atTop.eventually_ge_atTop (1:ℝ),
    ha.bound (show (0:ℝ)<1/4 by norm_num),
    hb.bound (show (0:ℝ)<1/400 by norm_num),
    (tendsto_rpow_atTop (show 0< α by linarith)).eventually_ge_atTop (4:ℝ)] with w hw hv hka hkb hαw
  intro n R x
  dsimp only
  intro hn hroot hend hmon hrec hstep hlast
  let v := log w
  let B := w/v
  let K := w^δ*v^2
  let Γ := 1/w^10
  have hw0 : 0< w := by linarith
  have hv0 : 0< v := by change 1≤ v at hv;linarith
  have hv2 : 0≤ v^2 := sq_nonneg v
  have hB : 0< B := div_pos hw0 hv0
  have hpow : v^2≤(1/4:ℝ)*w^(α-δ) := by
    simpa only [v,norm_eq_abs,abs_of_nonneg hv2,abs_of_pos (rpow_pos_of_pos hw0 _),
      show (2:ℝ)=(2:ℕ) by norm_num,rpow_natCast] using hka
  have hpow' : v^2≤(1/400:ℝ)*w^(1-c-α) := by
    simpa only [v,norm_eq_abs,abs_of_nonneg hv2,abs_of_pos (rpow_pos_of_pos hw0 _),
      show (2:ℝ)=(2:ℕ) by norm_num,rpow_natCast] using hkb
  have hK : K≤ w^α/4 := by
    calc
      _≤ w^δ*((1/4:ℝ)*w^(α-δ)) :=
        mul_le_mul_of_nonneg_left hpow (rpow_pos_of_pos hw0 _).le
      _=(1/4:ℝ)*(w^δ*w^(α-δ)) := by ring
      _=_ := by rw [←rpow_add hw0,show δ+(α-δ)=α by ring];ring
  have hΓ : Γ≤1 := by
    apply (div_le_one (pow_pos hw0 _)).mpr
    exact one_le_pow₀ (by linarith)
  have hΓ0 : 0≤ Γ := by dsimp [Γ]; positivity
  have hlarge : 0< w^α := rpow_pos_of_pos hw0 _
  have hdom : 400*v^2*w^α≤ w^(1-c) := by
    calc
      _≤400*((1/400:ℝ)*w^(1-c-α))*w^α :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow' (by norm_num)) hlarge.le
      _=w^(1-c-α)*w^α := by ring
      _=_ := by rw [←rpow_add hw0,show 1-c-α+α=1-c by ring]
  have hBc : 400*v*w^α≤ w^(1-c)/v := by
    apply (le_div_iff₀ hv0).mpr
    calc _=400*v^2*w^α := by ring
         _≤_ := hdom
  have hBc' : w^(1-c)/v≤ B := by
    apply div_le_div_of_nonneg_right _ hv0.le
    calc
      w^(1-c)≤ w^(1:ℝ) := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _=w := rpow_one w
  have hnv : 0< n := by
    by_contra! h
    have hh : n=0 := by omega
    rw [hh] at hend
    nlinarith only [hroot,hend,hK,hBc,hBc',hlarge,hv]
  have hsmall : ∃ j : ℕ, x j< w^α := by
    refine ⟨n-1,?_⟩
    have hn' : n-1< n := by omega
    have h := hlast (n-1) hn'
    rw [show n-1+1=n by omega] at h
    linarith only [h,hend,hK,hΓ,hαw]
  let k:=Nat.find hsmall
  have hk : k< n := by
    apply lt_of_le_of_lt (Nat.find_min' hsmall ?_) (show n-1< n by omega)
    have h := hlast (n-1) (by omega)
    rw [show n-1+1=n by omega] at h
    linarith only [h,hend,hK,hΓ,hαw]
  refine ⟨k,hk,?_,fun j hj=> le_of_not_gt (Nat.find_min hsmall hj)⟩
  have hremain := remaining_decrease hΓ0 hmon hrec hk.le
  have hnb : ((n-k:ℕ):ℝ)≤101*v := (by exact_mod_cast Nat.sub_le n k : ((n-k:ℕ):ℝ)≤ n).trans hn
  have hxn : x k< w^α := Nat.find_spec hsmall
  have hRk : R k≤102*v*w^α := by
    have hh := mul_le_mul_of_nonneg_left hxn.le (Nat.cast_nonneg (n-k))
    have hh' := mul_le_mul_of_nonneg_right hnb hlarge.le
    calc
      _≤ R n+((n-k:ℕ):ℝ)*x k := hremain
      _≤ K+((n-k:ℕ):ℝ)*w^α := add_le_add hend hh
      _≤ K+101*v*w^α := add_le_add le_rfl hh'
      _≤ w^α/4+101*v*w^α := add_le_add hK le_rfl
      _≤ _ := by nlinarith only [mul_nonneg (show 0≤ v-1 by linarith) hlarge.le,hlarge.le]
  by_contra! h
  have hret := retained_power hstep k hk.le
  have hret' : exp (-(k:ℝ))*B≤ R k := by
    calc
      _=(exp (-1:ℝ))^k*B := by rw [←exp_nat_mul]; congr 2; ring
      _≤(48/100:ℝ)^k*B := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (exp_pos _).le exp_le_retention _) hB.le
      _≤(48/100:ℝ)^k*R 0 := mul_le_mul_of_nonneg_left hroot (by positivity)
      _≤_ := hret
  have hex : exp (-c*v)≤ exp (-(k:ℝ)) := exp_le_exp.mpr (by linarith)
  have hh : w^(1-c)/v≤ R k := by
    calc
      _=exp (-c*v)*B := by
        have he : w^(1-c)=exp (-c*v)*w := by
          calc
            _=exp (log w*(1-c)) := rpow_def_of_pos hw0 _
            _=exp (-c*v+log w) := by congr 1; dsimp [v]; ring
            _=_ := by rw [exp_add,exp_log hw0]
        rw [he]
        dsimp only [B]
        ring
      _≤_ := (mul_le_mul_of_nonneg_right hex hB.le).trans hret'
  nlinarith only [hRk,hh,hBc,mul_pos hv0 hlarge]

#print axioms exp_le_retention
#print axioms many_large
end
end DotJac20261227.DayLargePath1913
