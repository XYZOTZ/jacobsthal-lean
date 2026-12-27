import DotJac20261227.DayCommonActual1951
import DotJac20261227.DayCanonicalActualOuterLow1912
import DotJac20261227.DayCanonicalFinalCore177

open Real Filter Finset JacobsthalQueue.Cell JacobsthalQueue.FinalBridge226
open scoped Topology BigOperators
namespace DotJac20261227.DayCanonicalCommonScale1951
open DotJac20261227.DayCommonGeometry1951 DotJac20261227.DayCommonActual1951
open DotJac20261227.DayCommonJ1951 DotJac20261227.Eq1950SharedCRT
open DotJac20261227.DayCanonicalActualOuterLow1912 DotJac20261227.DayCanonicalFinalCore177
open DotJac20261227.DayCanonicalOuterMass1911 DotJac20261227.DayCanonicalCriticalActual170
open DotJac20261227.DaySourceGrid170 DotJac20261227.DayLossScale170
open DotJac20261227.DayOuterModel170 DotJac20261227.DayInnerStrong1912
open DotJac20261227.DayGenuineRoot170 DotJac20261227.DayScheduledOuter170
open DotJac20261227.DayPathFamilies170 DotJac20261227.DayFirstStop170
open DotJac20261227.DayTrueLocalLoss170 DotJac20261227.DayLossPartition170
open DotJac20261227.DayRootAssembly170 DotJac20261227.DayOuter1893
noncomputable section
open Classical

def enclosure (w:ℝ) : ℝ := (⌈100*log w⌉₊:ℝ)/w^20
def errorThreshold (w δ:ℝ) : ℝ := 1/((w^δ)^2*(log w)^12)

/-- Actual padding/error rates are jointly uniform over all J*,J once
the actual low-node length has log_w J*≥100, a much weaker numerical
consequence of the true inner lower radius. -/
theorem actual_padding_scales {δ C : ℝ} (hδ:0<δ) (hδ':δ < 1) (hC:0< C) :
    ∀ᶠ w:ℝ in atTop,∀ Jstar J:ℝ,0< Jstar→Jstar ≤  J→100≤ log Jstar/log w →
      let u:=w/(log w)^12
      let η:=enclosure w
      2≤ Jstar ∧ u^(9/10:ℝ)≤ Jstar/2 ∧ u^(9/10:ℝ)≤η*J ∧
      0≤η ∧ C*(η+3/J)≤ errorThreshold w δ := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (13:ℝ)
    (show (0:ℝ)<18 by norm_num)).bound (show 0<1/(104*C) by positivity)
  filter_upwards [hsmall,eventually_ge_atTop (2:ℝ),
    tendsto_log_atTop.eventually_ge_atTop (1:ℝ)] with w hs hw hv
  intro Jstar J hstar hJ hlog
  let v:=log w
  let u:=w/v^12
  let η:=enclosure w
  let D:=w^δ
  have hw0:0< w:=by linarith
  have hw1:1≤ w:=by linarith
  have hv0:0< v:=by change 1≤ v at hv;linarith
  have hD0:0< D:=rpow_pos_of_pos hw0 _
  have hD:w^δ ≤  w:=by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hw1 hδ'.le
  have hJ0:0< J:=hstar.trans_le hJ
  have hJ100:w^100≤ Jstar:=by
    have hh:=exp_le_exp.mpr ((le_div_iff₀ hv0).mp hlog)
    rw [exp_log hstar] at hh
    have he : exp (100*log w)=w^(100:ℕ):=by
      rw [show (100:ℝ)=((100:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log hw0]
    exact he ▸ hh
  have hJw:w^100≤ J:=hJ100.trans hJ
  have hw2:2*w ≤  w^100:=by
    calc
      _≤ w*w:=mul_le_mul_of_nonneg_right hw hw0.le
      _=w^2:=by ring
      _≤ w^100:=pow_le_pow_right₀ hw1 (by norm_num)
  have hU0:0< u:=div_pos hw0 (pow_pos hv0 _)
  have hU:u ≤  w:=div_le_self hw0.le (one_le_pow₀ hv)
  have huPow:u^(9/10:ℝ)≤ w:=by
    calc
      _≤ w^(9/10:ℝ):=rpow_le_rpow hU0.le hU (by norm_num)
      _≤ w := by simpa only [rpow_one] using
        rpow_le_rpow_of_exponent_le hw1 (show (9/10:ℝ)≤1 by norm_num)
  have hn1:1≤(⌈100*v⌉₊:ℝ):=by
    linarith only [(Nat.le_ceil (100*v)),hv]
  have hn2:(⌈100*v⌉₊:ℝ)≤101*v:=by
    have hh:100*v ≤ 100*v+1:=by linarith
    have hc: (⌈100*v⌉₊:ℝ)<100*v+1:=Nat.ceil_lt_add_one (by positivity)
    linarith only [hc,hv]
  have hη0:0≤η:=by dsimp [η,enclosure];positivity
  have hηlo:1/w^20≤η:=by
    dsimp [η,enclosure]
    exact div_le_div_of_nonneg_right hn1 (pow_nonneg hw0.le _)
  have hηhi:η ≤ 101*v/w^20:=by
    dsimp [η,enclosure]
    exact div_le_div_of_nonneg_right hn2 (pow_nonneg hw0.le _)
  have hηJ:w ≤ η*J:=by
    calc
      _≤ w^80:=le_self_pow₀ hw1 (by norm_num)
      _=1/w^20*w^100:=by
        rw [show w^100=w^20*w^80 by rw [←pow_add]]
        field_simp [hw0.ne']
      _≤ _:=mul_le_mul hηlo hJw (by positivity) hη0
  have h3J:3/J ≤ 3*v/w^20:=by
    calc
      _≤3/w^100:=div_le_div_of_nonneg_left (by norm_num) (by positivity) hJw
      _≤3/w^20:=div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ hw1 (by norm_num))
      _≤ _:=div_le_div_of_nonneg_right (by linarith only [hv]) (by positivity)
  have herr : C*(η+3/J)≤ C*(104*v/w^20):=by
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact (add_le_add hηhi h3J).trans_eq (by ring)
  have hsmall' : v^13≤(1/(104*C))*w^18:=by
    simpa only [v,show (13:ℝ)=((13:ℕ):ℝ) by norm_num,rpow_natCast,
      show (18:ℝ)=((18:ℕ):ℝ) by norm_num,Real.norm_eq_abs,
      abs_of_nonneg (show 0≤ v^13 by positivity),abs_of_nonneg (show 0≤ w^18 by positivity)] using hs
  have hbound : C*(η+3/J)≤ errorThreshold w δ:=by
    change _≤1/(D^2*v^12)
    apply (le_div_iff₀ (show 0< D^2*v^12 by positivity)).mpr
    calc
      _≤ C*(104*v/w^20)*(D^2*v^12):=mul_le_mul_of_nonneg_right herr (by positivity)
      _≤ C*(104*v/w^20)*(w^2*v^12):=by gcongr
      _=104*C*v^13/w^18:=by
        rw [show w^20=w^2*w^18 by rw [←pow_add],show v^13=v*v^12 by ring]
        field_simp [hw0.ne']
      _≤1:=by
        apply (div_le_iff₀ (show 0< w^18 by positivity)).mpr
        have hh:0<104*C:=by positivity
        have ht:=mul_le_mul_of_nonneg_left hsmall' hh.le
        have he : (104*C)*((1/(104*C))*w^18)=w^18:=by
          field_simp [hh.ne']
        rw [he] at ht
        nlinarith only [ht]
  exact ⟨by linarith only [hw,hw2,hJ100],huPow.trans (by linarith only [hw2,hJ100]),
    huPow.trans hηJ,hη0,hbound⟩

/-- Actual low-node length, from accepted physical source fields.
The theorem works at any real stop policy and all its low nodes. -/
theorem low_length_large {d lam δ:ℝ} (hd:0< d) (hδ:0<δ) (hδ':δ < 1) (hlam:0< lam) :
    ∀ᶠ z:ℝ in atTop,∀stop:Stop,∀a∈outerH (Yd d z) lam z δ stop,
      outerR (Yd d z) lam z δ a ≤ (log z)^δ*(log (log z))^2 →
      0<((Yd d z:ℕ):ℝ)/(∏p∈a.1,(p:ℝ)) ∧
      100≤ log (((Yd d z:ℕ):ℝ)/(∏p∈a.1,(p:ℝ)))/log (log z) := by
  filter_upwards [actual_outer_low_fields hd hδ hδ' hlam,
    tendsto_log_atTop.eventually ((tendsto_rpow_atTop hδ).eventually_ge_atTop 200),
    tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_gt_atTop 0] with z hz hD hw hv
  intro stop a ha hlow
  obtain ⟨hY,hsel,_hR,_hr,_hup,_hv6,_hlo,hphysical,_hshift⟩:=hz stop a ha hlow
  let w:=log z
  let D:=w^δ
  let r:=log (((Yd d z:ℕ):ℝ)/(∏p∈a.1,(p:ℝ)))/log w
  have hr0:0<((Yd d z:ℕ):ℝ)/(∏p∈a.1,(p:ℝ)):=by
    apply div_pos (by exact_mod_cast hY)
    exact prod_pos (fun p hp=>by exact_mod_cast (hsel p hp).1.pos)
  have hD0:0< D:=by change 200≤ D at hD;linarith
  have hcoef:(99/100:ℝ)≤ sideMin a.2.2:=by cases a.2.2 <;> norm_num [sideMin]
  have hr := (le_div_iff₀ hD0).mp (hcoef.trans hphysical)
  have hshift : w^(-8:ℝ)≤1:=by
    rw [←rpow_zero w]
    exact rpow_le_rpow_of_exponent_le hw (by norm_num)
  change (99/100:ℝ)*D ≤  r+w^(-8:ℝ) at hr
  refine ⟨hr0,?_⟩
  linarith only [hr,hshift,hD]

/-- An actual violating local row forces a signed test deviation in
common coordinates. This scalar connector is independent of parity. -/
theorem defect_sign {N M C T:ℝ} (e:Bool) (hT:0< T)
    (hbad:2*T < if e then max 0 (C-N/M) else max 0 (N/M-C)) :
    (if e then (1:ℝ) else -1)*(N/M-C)< -2*T := by
  cases e
  · have hbad' : 2*T <  max 0 (N/M-C):=hbad
    have hstrict:2*T <  N/M-C:=by
      by_contra! hh
      exact not_lt_of_ge (max_le (by linarith) hh) hbad'
    change (-1:ℝ)*(N/M-C)< -2*T
    linarith only [hstrict]
  · have hbad' : 2*T <  max 0 (C-N/M):=hbad
    have hstrict:2*T <  C-N/M:=by
      by_contra! hh
      exact not_lt_of_ge (max_le (by linarith) hh) hbad'
    change (1:ℝ)*(N/M-C)< -2*T
    linarith only [hstrict]

/-- Genuine source test (1951)⇒(1929). The sole label-box geometric
input is the actual multiplicative enclosure Rcell Qminus ≤ pq ≤
exp(n0 ξ)Rcell Qminus, exactly the shared endpoint condition (1949).
The low node can have any stop history. Actual count equality, padding,
normalization and both strict signs are derived rather than assumed. -/
theorem actual_common_deviation {d lam δ:ℝ}
    (hd:0< d) (hδ:0<δ) (hδ':δ < 1) (hlam:0< lam) :
    ∀ᶠ z:ℝ in atTop,∀ (stop:Stop) (A:ℕ→ℕ) (t:State),
      t∈outerH (Yd d z) lam z δ stop →
      outerR (Yd d z) lam z δ t ≤ (log z)^δ*(log (log z))^2 →
      2/(((log z)^δ)^2*(log (log z))^12)< genuineDefect d lam δ z A t →
      ∀ p∈t.1,∀ Rcell Qminus:ℝ,0< Rcell→0< Qminus→
      let w:=log z
      let Y:=Yd d z
      let U:=cutoff w δ
      let P:=Nat.primesLE ⌊U⌋₊
      let q:=∏r∈t.1.erase p,r
      let pq:=p*q
      let J:=commonJ Y Rcell Qminus
      let η:=enclosure w
      let refVal:=C (endpointBeta z (retained z)) (kindF t.2.2)
        (outerR Y lam z δ t) (beta E (log w) P)
      Rcell*Qminus ≤ (pq:ℝ) → (pq:ℝ)≤ exp η*(Rcell*Qminus) →
      ∃ b s first:ℕ,∃ Ain:ℕ→ℕ,0< b ∧ b ≤  q ∧ s <  p ∧ first=b+q*s ∧
        0< first ∧ first ≤  pq ∧
        (∀r∈P,∀j:ℕ,(r:ℤ)∣((first:ℤ)+(pq:ℤ)*j)-(A r:ℤ) ↔
          (r:ℤ)∣(j:ℤ)-(Ain r:ℤ)) ∧
        (if t.2.2 then (1:ℝ) else -1)*
          (((avoidInterval 0 J P (fun r=>(Ain r:ℤ))).card:ℝ)/(J*V (retained z))-
             refVal)< -errorThreshold w δ := by
  obtain ⟨Cbound,u₀,hC,hu₀,hup⟩:=actual_common_J_error
  filter_upwards [actual_outer_low_fields hd hδ hδ' hlam,low_length_large hd hδ hδ' hlam,
    tendsto_log_atTop.eventually (actual_padding_scales hδ hδ' hC),
    retained_tends_infty.eventually_ge_atTop u₀,
    tendsto_log_atTop.eventually_gt_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1] with z hfields hlen hsc hu hw hv
  intro stop A t ht hlow hbad p hp Rcell Qminus hR hQ
  dsimp only
  intro hleft hright
  let w:=log z
  let v:=log w
  let Y:=Yd d z
  let U:=cutoff w δ
  let P:=Nat.primesLE ⌊U⌋₊
  let S:=t.1.erase p
  let q:=∏r∈S,r
  let pq:=p*q
  let J:=commonJ Y Rcell Qminus
  let η:=enclosure w
  let Jstar:ℝ:=(Y:ℝ)/pq
  let u:=retained z
  let T:=errorThreshold w δ
  let M:ℝ:=(Y:ℝ)*V u
  let m:=mass M t.1
  let refVal:=C (endpointBeta z u) (kindF t.2.2)
    (outerR Y lam z δ t) (beta E v P)
  obtain ⟨hY,hsel,_hrest⟩:=hfields stop t ht hlow
  have hppr:= (hsel p hp).1
  have hpu:= (hsel p hp).2
  have hS : ∀r∈S,r.Prime ∧ U < (r:ℝ):=fun r hr=>hsel r (mem_erase.mp hr).2
  have hpS:p∉S:=by simp [S]
  have hSet:insert p S=t.1:=insert_erase hp
  have hpqEq:pq=∏r∈t.1,r:=by
    rw [←hSet,prod_insert hpS]
  have hpq0:0< pq:=Nat.mul_pos hppr.pos (prod_pos (fun r hr=>(hS r hr).1.pos))
  have hpqr:0<(pq:ℝ):=by exact_mod_cast hpq0
  obtain ⟨hJstar0,hJlog⟩:=hlen stop t ht hlow
  have he:Jstar=(Y:ℝ)/(∏r∈t.1,(r:ℝ)):=by
    dsimp only [Jstar]
    rw [hpqEq,Nat.cast_prod]
  have hstar:0< Jstar:=by rw [he];exact hJstar0
  have hlog:100≤ log Jstar/v:=by rw [he];exact hJlog
  have hJstar:Jstar ≤ (J:ℝ):=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hR hQ) hleft).trans (Nat.le_ceil _)
  obtain ⟨h2,hL,hpad,hη,her⟩:=hsc Jstar J hstar hJstar hlog
  have hw0:0< w:=zero_lt_one.trans hw
  have huU:u ≤  U:=by
    have huW : u ≤  w:=div_le_self hw0.le (one_le_pow₀ hv)
    have hWU:w ≤  w^(w^δ):=by
      calc
        _=w^(1:ℝ):=(rpow_one w).symm
        _≤_:=rpow_le_rpow_of_exponent_le hw.le (one_le_rpow hw.le hδ.le)
    rw [show U=w^(w^δ) from edge_zero w δ hw0]
    exact huW.trans hWU
  have hsmall:Nat.primesLE ⌊u⌋₊⊆P:=by
    intro r hr
    obtain ⟨hlo,hpr⟩:=Nat.mem_primesLE.mp hr
    exact Nat.mem_primesLE.mpr ⟨hlo.trans (Nat.floor_mono huU),hpr⟩
  obtain ⟨b,s,first,Ain,hb,hbq,hs,hfirst,hf,hfp,hain,hbase⟩:=
    actual_shared_coordinates Y S p A U hS hppr hpu hpS
  have hsource:base Y t.1 P (fun r=>(A r:ℤ))=
      ((avoidInterval 0 (indexCount Y first pq) P (fun r=>(Ain r:ℤ))).card:ℝ):=by
    rw [←hSet]
    exact hbase
  have hmass:m=Jstar*V u:=by
    unfold m mass M
    rw [he]
    ring
  have hT:0< T:=by dsimp [T,errorThreshold];positivity
  have hvio : 2*T <  if t.2.2 then max 0 (refVal-base Y t.1 P (fun r=>(A r:ℤ))/m)
      else max 0 (base Y t.1 P (fun r=>(A r:ℤ))/m-refVal):=by
    rw [show 2*T=2/(((log z)^δ)^2*(log (log z))^12) by dsimp [T,errorThreshold,w];ring]
    exact hbad
  have hsig:=defect_sign (N:=base Y t.1 P (fun r=>(A r:ℤ))) (M:=m) (C:=refVal)
    (T:=T) t.2.2 hT hvio
  rw [hsource,hmass] at hsig
  have herror:=hup u hu P (fun r=>(Ain r:ℤ)) Y first pq Rcell Qminus η
    hsmall hpq0 hf hfp hR hQ hη hleft hright h2 hL hpad
  have herr : |((avoidInterval 0 J P (fun r=>(Ain r:ℤ))).card:ℝ)/(J*V u)-
      ((avoidInterval 0 (indexCount Y first pq) P (fun r=>(Ain r:ℤ))).card:ℝ)/(Jstar*V u)|≤ T :=
    herror.trans her
  exact ⟨b,s,first,Ain,hb,hbq,hs,hfirst,hf,hfp,hain,signed_transfer t.2.2 herr hsig⟩

#print axioms actual_common_deviation
#print axioms actual_padding_scales
#print axioms low_length_large
#print axioms defect_sign
end
end DotJac20261227.DayCanonicalCommonScale1951




