import DotJac20261227.DayLiteralRoot1951
import DotJac20261227.DayLiteralParent1951
import DotJac20261227.DayLiteralParentReport1951
import DotJac20261227.DayLiteralTracking1951
import DotJac20261227.DayCanonicalExactLowRoot1917

open Real Filter Finset JacobsthalQueue.Cell JacobsthalQueue.FinalBridge226
open scoped Topology BigOperators
namespace DotJac20261227.DayLiteralCommon1951
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open ErdosInverseHits ErdosInverseCells ErdosInverseCounts ProgressionSmallSieve
open BuchstabBridge LinearSieveFunctions NormalizedDeficits
open DotJac20261227.DayCanonicalCommonScale1951 DotJac20261227.DayLiteralTracking1951
open DotJac20261227.DayLiteralRoot1951 DotJac20261227.DayLiteralParentReport1951
open DotJac20261227.DayLiteralParent1951
open DotJac20261227.DayCommonGeometry1951 DotJac20261227.DayCommonJ1951
open DotJac20261227.Eq1950SharedCRT
open DotJac20261227.DayCanonicalActualOuterLow1912 DotJac20261227.DayCanonicalFinalCore177
open DotJac20261227.DayCanonicalOuterMass1911 DotJac20261227.DayCanonicalCriticalActual170
open DotJac20261227.DayCanonicalExactLowRoot1917 DotJac20261227.DayThetaPhysical1912
open DotJac20261227.DaySourceGrid170 DotJac20261227.DayLossScale170
open DotJac20261227.DayOuterModel170 DotJac20261227.DayInnerStrong1912
open DotJac20261227.DayGenuineRoot170 DotJac20261227.DayScheduledOuter170
open DotJac20261227.DayPathFamilies170 DotJac20261227.DayFirstStop170
open DotJac20261227.DayTrueLocalLoss170 DotJac20261227.DayLossPartition170
open DotJac20261227.DayRootAssembly170 DotJac20261227.DayOuter1893
open DotJac20261227.DayThinLayer231 DotJac20261227.DayTestingRecurrenceCore231
open DotJac20261227.Eq1946ActualSchemeFinite (smallPrimes)
open DotJac20261227.DayActualSchemeMeasure231
open DotJac20261227.Eq1946ActualSchemeDetection (qualifies)
open DotJac20261227.DayEarlyBadPrefix230 (μ)
noncomputable section
open Classical

/-- Total definition for the unique genuine parent slope, with arbitrary
value only outside the prime/cofactor domain. -/
def parentK (p q:ℕ) (A:ℕ→ℕ):ℕ :=
  if hp:p.Prime then
    let _ : NeZero p := ⟨hp.ne_zero⟩
    if h:q.Coprime p then parentSlope p q h (A p) (cofactorHit q A) else 0
  else 0

theorem parentK_eq {p q:ℕ} (A:ℕ→ℕ) (hp:p.Prime) (hq:q.Coprime p) [NeZero p]:
    parentK p q A=parentSlope p q hq (A p) (cofactorHit q A):=by
  unfold parentK
  rw [dite_eq_left hp,dite_eq_left hq]

/-- Original shared length (1951): the actual stopped-tree violation gives
a literal root deviation for the actual parent residue map (1950).
All left/cutoff coordinates, normalization and tracking are exact. -/
theorem actual_literal_deviation {d lam δ:ℝ}
    (hd:0<d) (hδ:0<δ) (hδ':δ<1) (hlam:0<lam):
    ∀ᶠ z:ℝ in atTop,∀ (stop:Stop) (A:ℕ→ℕ) (t:State),
      t∈outerH (Yd d z) lam z δ stop →
      outerR (Yd d z) lam z δ t≤(log z)^δ*(log (log z))^2 →
      2/(((log z)^δ)^2*(log (log z))^12)<genuineDefect d lam δ z A t →
      ∀ p∈t.1,∀ Rcell Qminus:ℝ,0<Rcell→0<Qminus→
      let w:=log z
      let v:=log w
      let Y:=Yd d z
      let R:=outerR Y lam z δ t
      let q:=∏r∈t.1.erase p,r
      let pq:=p*q
      let J:=commonJ Y Rcell Qminus
      let M:=Eq1939SourceVariance.mass J (smallPrimes w)
      let η:=enclosure w
      let k:=parentK p q A
      let b:=cofactorHit q A
      let Ain:=literalResidues p q k (b:ℤ) (fun r=>(A r:ℤ))
      Rcell*Qminus≤(pq:ℝ) → (pq:ℝ)≤exp η*(Rcell*Qminus) →
      0<J ∧ k<p ∧ (4/5:ℝ)*w^δ≤R ∧ R≤2*w^δ*v^2 ∧
      R-lam*v-1≤log J/v ∧
      (if t.2.2 then 2*DayThinActualRetention230.cutoffBeta w δ≤R
        else DayThinActualRetention230.cutoffBeta w δ≤R) ∧
      zList J w δ R M t.2.2 (fun r=>(Ain r:ℤ)) []/M < -errorThreshold w δ := by
  obtain ⟨Cbound,u₀,hC,hu₀,hup⟩:=actual_common_J_error
  filter_upwards [actual_outer_low_tracking hd hδ hδ' hlam,low_length_large hd hδ hδ' hlam,
    actual_low_root_exact hd hδ hδ',
    tendsto_log_atTop.eventually (actual_outer_beta_tight_lower hδ),
    tendsto_log_atTop.eventually (actual_padding_scales hδ hδ' hC),
    retained_tends_infty.eventually_ge_atTop u₀,
    tendsto_log_atTop.eventually_gt_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1] with z hfields hlen hexact hbeta hsc hu hw hv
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
  let Mbig:ℝ:=(Y:ℝ)*V u
  let m:=DayOuterModel170.mass Mbig t.1
  let R:=outerR Y lam z δ t
  let refVal:=C (endpointBeta z u) (kindF t.2.2) R (beta E v P)
  obtain ⟨hY,hsel,_hRmin,_hrmin,_hrmax,_hv6,_hphys,_hphys2,_hshift,htrack⟩:=hfields stop t ht hlow
  have hppr:=(hsel p hp).1
  have hpu:=(hsel p hp).2
  have hS:∀r∈S,r.Prime ∧ U<(r:ℝ):=fun r hr=>hsel r (mem_erase.mp hr).2
  have hpS:p∉S:=by simp [S]
  have hSet:insert p S=t.1:=insert_erase hp
  have hpqEq:pq=∏r∈t.1,r:=by rw [←hSet,prod_insert hpS]
  have hpq0:0<pq:=Nat.mul_pos hppr.pos (prod_pos (fun r hr=>(hS r hr).1.pos))
  let : NeZero p:=⟨hppr.ne_zero⟩
  let hqp:=cofactor_coprime_parent S p (fun r hr=>(hS r hr).1) hppr hpS
  let b:=cofactorHit q A
  let k:=parentSlope p q hqp (A p) b
  let first:=b+q*k
  let Ain:=literalResidues p q k (b:ℤ) (fun r=>(A r:ℤ))
  have hkEq:parentK p q A=k:=parentK_eq A hppr hqp
  obtain ⟨hb,hbq,hk,hf,hfp,_hc,_haff,hbase⟩:=actual_literal_parent Y S p A U hS hppr hpu hpS
  have hbase':base Y (insert p S) P (fun r=>(A r:ℤ))=
    ((avoidInterval 0 (indexCount Y first pq) P (fun r=>(Ain r:ℤ))).card:ℝ):=hbase
  obtain ⟨hJstar0,hJlog⟩:=hlen stop t ht hlow
  have he:Jstar=(Y:ℝ)/(∏r∈t.1,(r:ℝ)):=by dsimp only [Jstar];rw [hpqEq,Nat.cast_prod]
  have hstar:0<Jstar:=by rw [he];exact hJstar0
  have hlog:100≤log Jstar/v:=by rw [he];exact hJlog
  have hJstar:Jstar≤(J:ℝ):=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hR hQ) hleft).trans (Nat.le_ceil _)
  have hJpos:0<J:=by exact_mod_cast hstar.trans_le hJstar
  obtain ⟨h2,hL,hpad,hη,her⟩:=hsc Jstar J hstar hJstar hlog
  have hw0:0<w:=zero_lt_one.trans hw
  have hv0:0<v:=by change 1≤v at hv;linarith
  have hUeq:U=w^(w^δ):=edge_zero w δ hw0
  have huU:u≤U:=by
    have huW:u≤w:=div_le_self hw0.le (one_le_pow₀ hv)
    have hWU:w≤w^(w^δ):=by
      calc
        _=w^(1:ℝ):=(rpow_one w).symm
        _≤_:=rpow_le_rpow_of_exponent_le hw.le (one_le_rpow hw.le hδ.le)
    rw [hUeq]
    exact huW.trans hWU
  have hsmall:Nat.primesLE ⌊u⌋₊⊆P:=by
    intro r hr
    obtain ⟨hlo,hpr⟩:=Nat.mem_primesLE.mp hr
    exact Nat.mem_primesLE.mpr ⟨hlo.trans (Nat.floor_mono huU),hpr⟩
  have hsource:base Y t.1 P (fun r=>(A r:ℤ))=
      ((avoidInterval 0 (indexCount Y first pq) P (fun r=>(Ain r:ℤ))).card:ℝ):=by
    rw [←hSet]
    exact hbase'
  have hmass:m=Jstar*V u:=by unfold m mass Mbig;rw [he];ring
  have hT:0<T:=by dsimp [T,errorThreshold];positivity
  have hvio:2*T < if t.2.2 then max 0 (refVal-base Y t.1 P (fun r=>(A r:ℤ))/m)
      else max 0 (base Y t.1 P (fun r=>(A r:ℤ))/m-refVal):=by
    rw [show 2*T=2/(((log z)^δ)^2*(log (log z))^12) by dsimp [T,errorThreshold,w];ring]
    exact hbad
  have hsig:=defect_sign (N:=base Y t.1 P (fun r=>(A r:ℤ))) (M:=m) (C:=refVal) (T:=T) t.2.2 hT hvio
  rw [hsource,hmass] at hsig
  have herror:=hup u hu P (fun r=>(Ain r:ℤ)) Y first pq Rcell Qminus η
    hsmall hpq0 hf hfp hR hQ hη hleft hright h2 hL hpad
  have herr:|((avoidInterval 0 J P (fun r=>(Ain r:ℤ))).card:ℝ)/(J*V u)-
      ((avoidInterval 0 (indexCount Y first pq) P (fun r=>(Ain r:ℤ))).card:ℝ)/(Jstar*V u)|≤T:=herror.trans her
  have hdev:=signed_transfer t.2.2 herr hsig
  let M:=Eq1939SourceVariance.mass J (smallPrimes w)
  have hroot:=literal_root_discrepancy hw hv hδ.le J hJpos R t.2.2 (fun r=>(Ain r:ℤ))
  rw [root_mass] 
  have hM:M=(J:ℝ)*V u:=root_mass J w
  have hP:P=Nat.primesLE ⌊w^(w^δ)⌋₊:=by unfold P;rw [hUeq]
  have hraw:(if t.2.2 then (1:ℝ) else -1)*
      (((avoidInterval 0 J P (fun r=>(Ain r:ℤ))).card:ℝ)/(J*V u)-refVal)< -T:=hdev
  have hdevroot:zList J w δ R ((J:ℝ)*V u) t.2.2 (fun r=>(Ain r:ℤ)) []/((J:ℝ)*V u)< -T:=by
    rw [show ((J:ℝ)*V u)=(J:ℝ)*V (w/(log w)^12) from rfl] 
    rw [hroot]
    rw [←hP]
    change signed t.2.2 (((avoidInterval 0 J P (fun r=>(Ain r:ℤ))).card:ℝ)/(J*V u)-refVal)< -T
    cases he:t.2.2 <;> simpa [signed,he] using hraw
  obtain ⟨_,hRexact⟩:=hexact stop t ht hlow
  have hbEq:beta E v P=DayThinActualRetention230.cutoffBeta w δ:=by rw [hP];exact (literal_root_beta w δ).2
  have hrootRatio:(if t.2.2 then 2*DayThinActualRetention230.cutoffBeta w δ≤R else DayThinActualRetention230.cutoffBeta w δ≤R):=by
    change (if t.2.2 then (2:ℝ) else 1)*beta E v P≤R at hRexact
    rw [hbEq] at hRexact
    cases he:t.2.2 <;> simpa [he] using hRexact
  have hRlo:(4/5:ℝ)*w^δ≤R:=by
    have hβ:(999/1000:ℝ)*w^δ≤beta E v P:=by rw [hP];exact hbeta
    change (if t.2.2 then (2:ℝ) else 1)*beta E v P≤R at hRexact
    cases he:t.2.2 <;> simp [he] at hRexact <;> nlinarith only [hRexact,hβ,rpow_nonneg hw0.le δ]
  have hJlog':R-lam*v-1≤log J/v:=by
    change |R-(log ((Y:ℝ)/(∏r∈t.1,(r:ℝ)))/v+lam*v)|≤1 at htrack
    rw [←he] at htrack
    have hh:=div_le_div_of_nonneg_right (log_le_log hstar hJstar) hv0.le
    linarith only [(abs_le.mp htrack).2,hh]
  have hRhi:R≤2*w^δ*v^2:=by
    change R≤w^δ*v^2 at hlow
    linarith only [hlow,show 0≤w^δ*v^2 by positivity]
  rw [hkEq]
  exact ⟨hJpos,hk,hRlo,hRhi,hJlog',hrootRatio,hdevroot⟩

#print axioms parentK_eq
#print axioms actual_literal_deviation
end
end DotJac20261227.DayLiteralCommon1951