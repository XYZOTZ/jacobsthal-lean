import DotJac20261227.DayActualBoxScales1953
import DotJac20261227.DayFirstStructured1953
import DotJac20261227.DayFixedFraction1958
import DotJac20261227.DaySmallCandidate1948
import DotJac20261227.DayActualRationalTable1952
import DotJac20261227.Eq1946ActualSchemeStateFields
import DotJac20261227.Eq1946ActualSchemeFullBoxPrimes
import DotJac20261227.Eq1946ActualSchemeMarkedSizeTag
import DotJac20261227.Eq1946ActualSchemeCandidateFive
import DotJac20261227.Eq1946ActualSchemeAllC

open Finset Real Filter JacobsthalQueue.FinalBridge226
open scoped BigOperators Topology
namespace DotJac20261227.DayActualCandidateCoverage177
open OAI.Erdos970 ErdosInversePrimeBin ErdosInverseAlignment ErdosInverseStructured ErdosVarianceSmallModel
open ErdosInverseCells
open DotJac20261227.DayActualBoxScales1953
open DotJac20261227.DayFixedFraction1958 DotJac20261227.DaySmallCandidate1948
open DotJac20261227.DayActualRationalTable1952 DotJac20261227.DayFinalCandidateAggregate1948
open DotJac20261227.DayLiteralCommon1951 DotJac20261227.DayLiteralParentReport1951
open DotJac20261227.DayActualCRTGroup1953 DotJac20261227.DayRichLineFull1953
open DotJac20261227.DayCanonicalCommonScale1951 DotJac20261227.DayCommonJ1951
open DotJac20261227.DayCommonGeometry1951 DotJac20261227.Eq1950SharedCRT
open DotJac20261227.Eq1946ActualSchemeStateFields DotJac20261227.Eq1946ActualSchemeFullBoxPrimes
open DotJac20261227.Eq1946ActualSchemeMarkedSizeTag DotJac20261227.Eq1946ActualSchemeCofactorGeometry
open DotJac20261227.Eq1946ActualSchemeNamedCell DotJac20261227.Eq1946ActualSchemeMarkedTransport
open DotJac20261227.Eq1946ActualSchemeBoxTransport DotJac20261227.Eq1946ActualSchemePairExact
open DotJac20261227.Eq1946ActualSchemeCandidateFive DotJac20261227.Eq1946ActualSchemeAllC
open DotJac20261227.Eq1946ActualSchemeCoveredBox DotJac20261227.Eq1911AllTerminal
open DotJac20261227.Eq1916OriginalLabels DotJac20261227.Eq1908OriginalGrid
open DotJac20261227.Eq1909ActualResiduals DotJac20261227.Eq1952ActualTable
open DotJac20261227.DayCanonicalFinalCore177 DotJac20261227.DayCanonicalOuterMass1911
open DotJac20261227.DayCanonicalCriticalActual170
open DotJac20261227.DayGenuineRoot170 DotJac20261227.DaySourceGrid170
open DotJac20261227.DayPathFamilies170 DotJac20261227.DayFirstStop170
open DotJac20261227.MorningStopTrace177 DotJac20261227.MorningStopCertifiedPath177
open DotJac20261227.MorningStopScales177
open DotJac20261227.Eq1946EffectiveSource DotJac20261227.Eq1946SmallMovingScales
open DotJac20261227.Eq1946ActualSchemeFinite (smallPrimes)
open DotJac20261227.Eq1939SourceVariance DotJac20261227.DayThinLayer231
open DotJac20261227.DayEarlyBadPrefix230 (μ)
noncomputable section
open Classical
set_option maxHeartbeats 16000000

/-- Lemma233, original actual labelled box: the genuine candidate table
is finite, independently chosen before the concrete primes, and all but
w^-5 relative marked weight are covered. Every geometric, analytic,
Bernoulli, polynomial, CRT, and small-height step refers to the same
original marked state. -/
theorem actual_candidate_coverage {d lam δ α₁ α₂ α₃:ℝ}
    (hd:0<d) (hlam:0<lam) (hlam':lam≤3/2)
    (hδ:0<δ) (hδ':δ<1) (hSlack:μ*lam<δ-δ^2/2):
    CandidateCoverageFive d lam δ α₁ α₂ α₃ := by
  obtain ⟨X0,_hX0,hrare⟩:=actual_fixed_fraction_rare hδ hδ' hSlack hlam'
  unfold CandidateCoverageFive
  filter_upwards [tendsto_log_atTop.eventually (DayFirstStructured1953.first_structured_weight hδ hδ' hlam' hSlack),
    tendsto_log_atTop.eventually hrare,
    tendsto_log_atTop.eventually actual_box_scales,
    actual_cofactor_box_geometry (α₁:=α₁) (α₂:=α₂) (α₃:=α₃) hd hlam hδ hδ',
    tendsto_log_atTop.eventually (named_cell_geometry hδ hδ'),
    actual_marked_state_fields (α₁:=α₁) (α₂:=α₂) (α₃:=α₃) hd hlam hδ hδ',
    actual_marked_size_tag (α₁:=α₁) (α₂:=α₂) (α₃:=α₃) hd hlam hδ hδ',
    actual_literal_deviation hd hδ hδ' hlam,
    tendsto_log_atTop.eventually (gap_eventually hδ'),
    tendsto_log_atTop.eventually_ge_atTop (max X0 2000),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (1:ℝ)] with z hfirst hrare hsc hco hcell hstate hsize hdev hg hw' hv
  intro A n hn u hu j
  cases n with
  | zero=>exact Fin.elim0 j
  | succ n=>
    let w:=log z
    let v:=log w
    let Y:=Yd d z
    let R:=cellR u j
    let η:=cellXi u j
    let α:=cellAlpha u j
    let S:=Qplus u j
    let L:=Qminus u j
    let P:=designatedBin u j
    let Q:=cofactorAt u j
    let B:=markedPairs d lam δ α₁ α₂ α₃ z A u j
    let stop:=genuineStop d lam δ α₁ α₂ α₃ z A
    let R0:=initial Y lam z-∑i,(repr u i-w^(-10:ℝ))
    let e₀:=parityAt true (n+1)
    let J:=commonJ Y R L
    let M:=DotJac20261227.Eq1939SourceVariance.mass J (smallPrimes w)
    let Z0:=groupScale w
    let T:=sourceRationalList P (fun t=>(A t:ℤ)) S R Z0 (threshold w)
    have hw:2000≤w:=(le_max_right X0 2000).trans hw'
    have hwX:X0≤w:=(le_max_left X0 2000).trans hw'
    have hw0:0<w:=by linarith
    have hw1:1<w:=by linarith
    have hw2:2≤w:=by linarith
    have hv0:0<v:=by change 1≤v at hv;linarith
    have hanti:StrictAnti u:=(terminalLabels_iff.mp hu).1
    have hBsub:B⊆P×ˢQ:=filter_subset _ _
    by_cases hB:B.Nonempty
    · obtain ⟨hdes,_hQeq,hL,hR,hSlo,hShi,_hSratio,hQcount,hQbounds,hpairBounds,hTable⟩:=hco A n hn u hanti j hB
      obtain ⟨hPbin,hRlo,hRlog,hRloglo,hRloghi,hα,hαlo,_hθlo,_hθhi,hη0,hηlo,hηhi,hnlo,hnhi⟩:=hcell (n+1) u j hdes
      have hPbin' : P=primeBin R η:=hPbin
      have hS0:0≤S:=(exp_pos _).le.trans hSlo
      obtain ⟨hZ2,hZ4,hηenclosure⟩:=hsc
      have hRloglo' : w/(10^5*v^2)≤log R:=by norm_num;exact hRloglo
      have hRhi:R≤exp (w/100):=by
        calc
          R=exp (log R):=(exp_log hR).symm
          _≤_:=exp_le_exp.mpr hRloghi
      have hXR:X0≤R:=hwX.trans (by
        calc
          w=w^1:=by simp
          _≤w^200:=pow_le_pow_right₀ hw1.le (by norm_num)
          _≤R:=hRlo)
      have hη1:η≤1:=hηhi.trans (by
        apply (div_le_one (pow_pos hw0 _)).mpr
        exact (show (2:ℝ)≤2^20 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hw2 _))
      have hηxi:xi v/3≤η:=by
        unfold xi
        rw [show exp v=w from exp_log hw0]
        rw [div_div,show w^20*3=3*w^20 by ring]
        exact (div_le_div_of_nonneg_left (show 0≤(1:ℝ) by norm_num) (by positivity) (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)≤3) (by positivity))).trans hηlo
      have hZeq:Z0=Eq1946SmallMovingScales.Z v:=by unfold Z0 groupScale Eq1946SmallMovingScales.Z;rw [show exp v=w from exp_log hw0]
      obtain ⟨pq₀,hpq₀⟩:=hB
      obtain ⟨hp₀,hq₀⟩:=mem_product.mp (hBsub hpq₀)
      have hPn:0<P.card:=card_pos.mpr ⟨pq₀.1,hp₀⟩
      have hQn:0<Q.card:=card_pos.mpr ⟨pq₀.2,hq₀⟩
      have hPprime:∀p∈P,p.Prime:=by
        intro p hp
        rw [hPbin'] at hp
        exact ((mem_primeBin hR.le hη0.le p).mp hp).1
      have hQfields:∀q∈Q,0<q ∧ Squarefree q ∧ (∀p∈q.primeFactors,p.Prime ∧ cutoff w δ<(p:ℝ)) ∧ ∀p∈P,q.Coprime p:=
        fun q hq=>actual_cofactor_outer_primes hw1 hg u hanti j hq
      have hQsf:∀q∈Q,Squarefree q ∧ (q:ℝ)≤S:=fun q hq=>⟨(hQfields q hq).2.1,(hQbounds q hq).2⟩
      have hQP:∀q∈Q,∀p∈P,q.Coprime p:=fun q hq=>(hQfields q hq).2.2.2
      have hPouter:∀p∈P,w^(w^δ)<(p:ℝ):=by
        intro p hp
        rw [←edge_zero w δ hw0]
        exact (full_box_outer_primes hw1 hg u hanti j (pq:=(p,pq₀.2)) (mem_product.mpr ⟨hp,hq₀⟩)).2.1
      have hQouter:∀q∈Q,∀p∈q.primeFactors,w^(w^δ)<(p:ℝ):=by
        intro q hq p hp
        rw [←edge_zero w δ hw0]
        exact ((hQfields q hq).2.2.1 p hp).2
      have hbin:∀p∈P,R<(p:ℝ) ∧ (p:ℝ)≤2*R:=by
        intro p hp
        rw [hPbin'] at hp
        obtain ⟨_,hlo,hhi⟩:=(mem_primeBin hR.le hη0.le p).mp hp
        exact ⟨hlo,hhi.trans (mul_le_mul_of_nonneg_right (by linarith) hR.le)⟩
      have hPlarge:∀p∈P,(exp w)^α≤(p:ℝ):=by
        intro p hp
        have he:(exp w)^α=R:=by
          unfold α cellAlpha
          rw [rpow_def_of_pos (exp_pos _),log_exp,show w*(log R/w)=log R by field_simp [hw0.ne'],exp_log hR]
        rw [he]
        exact (hbin p hp).1.le
      have hpR:∀p∈P,R≤(p:ℝ) ∧ (p:ℝ)≤2*R ∧ 0≤log (p:ℝ) ∧ log (p:ℝ)≤2*w:=by
        intro p hp
        have hp0:0<(p:ℝ):=hR.trans (hbin p hp).1
        have hp1:1≤(p:ℝ):=by exact_mod_cast (hPprime p hp).one_le
        have hlog:log (p:ℝ)≤log (2*R):=log_le_log hp0 (hbin p hp).2
        rw [log_mul (by norm_num) hR.ne'] at hlog
        exact ⟨(hbin p hp).1.le,(hbin p hp).2,log_nonneg hp1,by linarith only [hlog,hRloghi,hw,log_le_self (show 0≤(2:ℝ) by norm_num)]⟩
      have hplog:∀p∈P,w/(10^5*v^2)≤log (p:ℝ):=by
        intro p hp
        exact hRloglo'.trans (log_le_log hR (hbin p hp).1.le)
      obtain ⟨hlo,hweight⟩:=box_weight_enclosure hw1 hR hL hηenclosure hpairBounds
      have hfields:∀pq∈B,
          0<J ∧ parentK pq.1 pq.2 A<pq.1 ∧ (4/5:ℝ)*w^δ≤R0 ∧ R0≤2*w^δ*v^2 ∧
          R0-lam*v-1≤log J/v ∧
          (if e₀ then 2*DayThinActualRetention230.cutoffBeta w δ≤R0 else DayThinActualRetention230.cutoffBeta w δ≤R0) ∧
          zList J w δ R0 M e₀ (fun t=>(literalResidues pq.1 pq.2 (parentK pq.1 pq.2 A) (cofactorHit pq.2 A:ℤ) (fun r=>(A r:ℤ)) t:ℤ)) []/M < -1/((w^δ)^2*v^12) ∧
          S≤2*(pq.2:ℝ):=by
        intro pq hpq
        obtain ⟨_,_,t,ht,_,hprod⟩:=mem_filter.mp hpq
        obtain ⟨hRt,he,hpt,hqf,_,_,hS2⟩:=hstate A n hn u hanti j pq hpq t ht hprod
        have hbad: t∈genuineBad d lam δ α₁ α₂ α₃ z A:=(mem_filter.mp ht).1
        obtain ⟨hvisit,hlow,hviolate⟩:=mem_filter.mp hbad
        have hqsf:Squarefree pq.2:=(hQsf pq.2 (mem_product.mp (hBsub hpq)).2).1
        have hqprod:pq.2=∏r∈t.1.erase pq.1,r:=by
          rw [←hqf,Nat.prod_primeFactors_of_squarefree hqsf]
        have hh:=hdev stop A t hvisit hlow hviolate pq.1 hpt R L hR hL
        dsimp only at hh
        rw [←hqprod] at hh
        have hh':=hh (hpairBounds pq (hBsub hpq)).1 (hpairBounds pq (hBsub hpq)).2
        rw [hRt,he] at hh'
        obtain ⟨hJ,hk,hrlo,hrhi,hJlog,hBeta,hnegative⟩:=hh'
        rw [show -errorThreshold (log z) δ = -1/((w^δ)^2*v^12) by unfold errorThreshold;change -(1/((w^δ)^2*v^12)) = _;ring] at hnegative
        exact ⟨hJ,hk,hrlo,hrhi,hJlog,hBeta,hnegative,hS2⟩
      obtain ⟨hJ,_,hR0,hR0hi,hJlog,hBeta,_,_⟩:=hfields pq₀ hpq₀
      have hfirst':∑pq∈nonstructuredBad w R S Z0 P A B,pairWeight pq≤1/w^6*(∑pq∈P×ˢQ,pairWeight pq):=by
        have hweight' : ∀pq∈P×ˢQ,1/(exp (enclosure w)*(R*L))≤DayFirstStructured1953.pairWeight pq ∧ DayFirstStructured1953.pairWeight pq≤2*(1/(exp (enclosure w)*(R*L))):=by
          intro pq hpq
          simpa only [DayFirstStructured1953.pairWeight,Eq1946ActualSchemeBoxTransport.pairWeight,Nat.cast_mul] using hweight pq hpq
        have hh:=hfirst R0 J e₀ hJ hR0 hR0hi hJlog hBeta P Q A R S α
          (1/(exp (enclosure w)*(R*L))) hPn hQn hlo hPprime hPlarge hpR hplog hRlo hRhi hSlo hShi hZ2 hZ4 hα hαlo hRlog hnlo hnhi hQcount hQsf hQP hPouter hQouter hweight'
          (nonstructuredBad w R S Z0 P A B) ((filter_subset ..).trans hBsub)
          (fun pq hpq=>by
            obtain ⟨hb,hN⟩:=mem_filter.mp hpq
            exact ⟨hN,(hfields pq hb).2.2.2.2.2.2.1⟩)
        simpa only [DayFirstStructured1953.pairWeight,Eq1946ActualSchemeBoxTransport.pairWeight,Nat.cast_mul] using hh
      have hTcard:(T.card:ℝ)≤w^67:=by
        apply le_trans _ hTable
        exact_mod_cast actual_rational_list_card P (fun t=>(A t:ℤ)) w (repr u j) S hw1 ((exp_pos _).le.trans hSlo)
      have hhigh:∀r∈T,∀q∈Q,
          ∑p∈P.filter (fun p=>(p,q)∈heightBad w δ R Z0 A B r),1/(p:ℝ)≤
            2/w^90*(∑p∈P,1/(p:ℝ)):=by
        intro r hr q hq
        let F:=P.filter (fun p=>(p,q)∈heightBad w δ R Z0 A B r)
        by_cases hF:F.Nonempty
        · obtain ⟨p,hpf⟩:=hF
          obtain ⟨hpp,hpf'⟩:=mem_filter.mp hpf
          obtain ⟨hpq,ha,hD,hTall⟩:=mem_filter.mp hpf'
          have hS2: S≤2*(q:ℝ):=(hfields (p,q) hpq).2.2.2.2.2.2.2
          have hrnum:|(r.num:ℝ)|≤S*R*Z0^10:=by
            have hh:=((mem_sourceRationalList P (fun t=>(A t:ℤ)) hS0 hR.le r).mp hr).1
            simpa only [Nat.cast_natAbs,Int.cast_abs] using hh
          have hTlog:w^δ*v^5≤log (totalScale R (H A r q:ℝ) (C0 A r q:ℝ)):=by
            have hh:=log_lt_log (rpow_pos_of_pos hw0 _) hTall
            rw [log_rpow hw0] at hh
            unfold cs at hh
            change w^δ*v^4*v<_ at hh
            rw [show w^δ*v^5=w^δ*v^4*v by ring]
            exact hh.le
          have hPprime':∀p∈primeBin R η,p.Prime:=by rw [←hPbin'];exact hPprime
          have hFsub:F⊆primeBin R η:=by rw [←hPbin'];exact filter_subset _ _
          rw [hZeq] at hD hrnum
          have hh:=hrare R0 J e₀ hJ hR0 hR0hi hJlog hBeta R η S A r q hPprime' hXR hηxi hη1
            (hQsf q hq).1 (hQouter q hq) hS2 hD hrnum hRloglo' hTlog F hFsub
              (fun p hp=>by
                obtain ⟨hpP,hx⟩:=mem_filter.mp hp
                obtain ⟨hpq,ha,_,_⟩:=mem_filter.mp hx
                exact ⟨hQP q hq p hpP,ha,(hfields (p,q) hpq).2.2.2.2.2.2.1⟩)
          rw [←hPbin'] at hh
          exact hh.2
        · have hF0:F=∅:=not_nonempty_iff_eq_empty.mp hF
          change ∑p∈F,1/(p:ℝ)≤_
          rw [hF0,sum_empty]
          exact mul_nonneg (by positivity) (sum_nonneg fun p _=>by positivity)
      have hsmall:∀pq∈B,∀r∈T,
        aligns (fun t=>(A t:ℤ)) r pq.1 →
        totalScale R (H A r pq.2:ℝ) (C0 A r pq.2:ℝ)≤w^(cs w δ) →
        admissible w (cs w δ) Y (r.num,r.den) ∧
          ∀t∈(pq.1*pq.2).primeFactors,cs w δ<tag w δ t→agrees (fun t=>(A t:ℤ)) (r.num,r.den) t:=by
        intro pq hpq r hr ha hH
        obtain ⟨hpP,hqQ⟩:=mem_product.mp (hBsub hpq)
        obtain ⟨_,hqY,hRqY,htg⟩:=hsize A (n+1) u hanti j pq hpq
        exact small_actual_candidate A r pq.2 pq.1 Y w δ R hw2 hR (hQsf pq.2 hqQ).1
          (hPprime pq.1 hpP) ha (by exact_mod_cast hqY) hRqY hH htg
      obtain ⟨hcard,hallow,hun⟩:=actual_candidate_aggregate w δ R S Z0 Y A P Q B hBsub hw2 hfirst' hTcard hhigh hsmall
      let T':=candidateTable w δ Y T
      refine ⟨T',hcard,hallow,?_⟩
      change ∑pq∈uncovered w δ A B T',pairWeight pq≤w^(-5:ℝ)*(∑pq∈P×ˢQ,pairWeight pq)
      exact hun.trans (mul_le_mul_of_nonneg_right (candidate_power hw2) (sum_nonneg fun x _=>nonnegative_pair x))
    · have hBempty:B=∅:=not_nonempty_iff_eq_empty.mp hB
      refine ⟨∅,by simpa using (pow_nonneg hw0.le 67),by simp,?_⟩
      change ∑pq∈uncovered w δ A B ∅,pairWeight pq≤_
      rw [hBempty]
      simp only [uncovered,filter_empty,sum_empty]
      exact mul_nonneg (by positivity) (sum_nonneg fun x _=>nonnegative_pair x)

/-- The original entire range of legal source parameters, with no
remaining marked-deviation, detection, or asymptotic input. -/
theorem actual_remaining_coverage_five : RemainingCandidateCoverageFive := by
  intro d lam δ α₁ α₂ α₃ hd hdl hlC hδ hδα h12 h23 h3 hSlack
  have hC:Cstar<3/2:=(show Cstar<1.4994651597155250444 from DotJac20261227.DayCriticalDecimal.critical_decimal_interval.2).trans (by norm_num)
  exact actual_candidate_coverage hd (hd.trans hdl) (hlC.le.trans hC.le) hδ (hδα.trans (h12.trans (h23.trans h3))) hSlack

/-- Entire original global coefficient, unconditional at the exact
rational decimal endpoint established by the certified Euler constant. -/
theorem actual_global_decimal {c:ℝ} (hc:c<1.4994651597155250443):
    ∀ᶠ k:ℕ in atTop,(JacobsthalResearch.h k:ℝ)≤JacobsthalQueue.squareScale c k :=
  below_decimal_of_coverage_five actual_remaining_coverage_five hc

#print axioms actual_candidate_coverage
#print axioms actual_remaining_coverage_five
#print axioms actual_global_decimal
end
end DotJac20261227.DayActualCandidateCoverage177