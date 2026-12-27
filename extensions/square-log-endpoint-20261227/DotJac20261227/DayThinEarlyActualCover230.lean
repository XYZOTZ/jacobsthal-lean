import DotJac20261227.DayThinBetaContinuous230
import DotJac20261227.DayThinEarlyDeviation230
import DotJac20261227.DayThinEarlyScales230
import DotJac20261227.DayEarlyBadPrefix230
import DotJac20261227.Eq1916ActualCover

open Real Filter Finset Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal ProbabilityTheory
namespace DotJac20261227.DayThinEarlyActualCover230
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open FiniteHistoryTransport FinitePathMeasures FinitePathGeometry TransitionKernels
open HarmonicWeightKernel ArrivalKernelGeometry RegeneratingInverseBands
open Erdos970Dependency.MarkedVisits
open DotJac20261227.DayThinActualRetention230 DotJac20261227.DayThinRates230
open DotJac20261227.DayThinBetaWalkFields230 DotJac20261227.DayThinBetaContinuous230
open DotJac20261227.DayThinBetaRectangle230 DotJac20261227.DayThinEarlyScales230
open DotJac20261227.DayThinEarlyDeviation230 DotJac20261227.DayEarlyBadPrefix230
open DotJac20261227.DayEarlySplit230 DotJac20261227.DayEarlyTruncScalar230
open DotJac20261227.Eq1916AllFields DotJac20261227.Eq1916WordRows DotJac20261227.Eq1916AllLinks
open DotJac20261227.MorningBetaMesh170 DotJac20261227.DayThinEarlyRates230
open DotJac20261227.Eq1916PathCells DotJac20261227.Eq1916WeightedCut
open DotJac20261227.Eq1916PrefixTail DotJac20261227.Eq1916ActualCover
open DotJac20261227.Eq1916TailTransfer
noncomputable section
open Classical
set_option maxHeartbeats 1000000

theorem μ_pos : 0  <  μ := by
  have h:=Eq1905Speed.actual_drift_pos
  rw [Eq1905Calibration.drift_critical_reciprocal] at h
  exact h

/-- For any true early-truncation column, its actual reciprocal beta
rectangle is covered a.e. by a genuine compact bad-prefix event and
the actual small terminal physical radius/ratio box. The speed failure
is derived from the true retained rate sum and actual cost clock. -/
theorem actual_early_cover {δ lam ε:ℝ}
    (hδ:0  <  δ) (hδ1:δ  <  1) (hε:0  <  ε) (hεd:2*ε  <  δ)
    (hSlack:μ*lam+5*ε  <  δ-δ^2/2) :
    ∀ᶠ w:ℝ in atTop,∀ (R:ℝ) (e₀:Bool) (I:List ℕ) (r b C:ℝ) (e:Bool),
      ActualWalk w δ R lam e₀ I r b C e → I≠[] → 
      (4/5:ℝ)*w^δ  ≤  R  →  R  ≤  2*w^δ*(log w)^2  → 
      (if e₀ then 2*cutoffBeta w δ  ≤  R else cutoffBeta w δ  ≤  R) → 
      r  ≤  10*log w → C  <  lam*log w+2*parameterA w → 
      ∀s:State,bit s=e₀ → 
      currentExponent (log (R+shift w)) (s,0)=cutoffBeta w δ → 
      let n:=I.length
      let gauge:=log (R+shift w)
      ∀ᵐ h ∂pathKernel harmonicKernel n (fun _=>(s,0)),
        h∈betaCylinder w gauge I → ∃j:Fin (n+1),
          histPrefix (Nat.lt_succ_iff.mp j.isLt) h∈compactBad j.val (log w) ε (20/ε)  ∧ 
          last n h∈terminal gauge (11*log w) (20*log w) := by
  have hdev:=tendsto_log_atTop.eventually (early_terminal_deviation hδ hδ1 hε hεd μ_pos hSlack)
  filter_upwards [actual_continuous_geometry hδ,actual_log_scales hδ hε,hdev,
    actual_sampling_rates hδ hδ1,uniform_shift_budget,
    tendsto_log_atTop.eventually_ge_atTop (10:ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (1:ℝ)] with w hgeom hsc hd hrate hσ hv hl
  intro R e₀ I r b C e path hne hRl hRu hroot hterm hC s hside hcut
  let n:=I.length
  let v:=log w
  let r₀:=R+shift w
  let g₀:=log r₀
  let root:Hist CostState 0:=fun _=>(s,0)
  have hv0:0  <  v:=by change 10  ≤  v at hv;linarith
  obtain ⟨hr₀,hlogL,hlogU,hlogEnd⟩:=hsc R hRl hRu
  have hrootGap:gapValue g₀ (last 0 root)=r₀:=by
    change exp (log r₀-0)=r₀
    rw [sub_zero,exp_log hr₀]
  have hlen:I.length  ≤  height w:=by
    induction path with
    | root=>simp
    | @step I r b C e p path hn ht hp hord hkeep _=>simp;omega
  have hn:(n:ℝ)  ≤  9*v:=(by exact_mod_cast hlen : (n:ℝ)  ≤  (height w:ℝ)).trans (A_bounds hv hl).2.2
  obtain ⟨hmem,_,_,hr,hCeq,_⟩:=walk_index_fields path
  dsimp only
  filter_upwards [every_fields g₀ root n] with h hfields
  intro hh
  let u:ℕ → ℝ:=fun j=>currentExponent g₀ (atTotal h (j+1))
  let L:ℕ → ℝ:=fun j=>log (rad r₀ u j)
  let c:ℕ → ℝ:=fun j=>rate w (pick I j)
  have hu:∀j < n,lower w I j  ≤  u j  ∧  u j  ≤  upper w I j:=by
    intro j hj
    have hword:=mem_word_at _ n h hh j hj
    change currentExponent g₀ (atIdx h (j+1) hj)∈Ioc (lower w I j) (upper w I j) at hword
    change lower w I j ≤ currentExponent g₀ (atTotal h (j+1)) ∧ currentExponent g₀ (atTotal h (j+1)) ≤ upper w I j
    rw [atTotal_eq h hj] 
    exact ⟨hword.1.le,hword.2⟩
  obtain ⟨huLow,hdom,hpos,herr⟩:=hgeom R lam e₀ I r b C e path hne hroot u hu
  have hg (j:ℕ) (hj:j ≤ n):gapValue g₀ (atTotal h j)=rad r₀ u j:=by
    rw [(hfields j hj).1,hrootGap]
    rfl
  have hbit (j:ℕ) (hj:j ≤ n):bit (atTotal h j).1=bitAt e₀ j:=by
    rw [(hfields j hj).2]
    change bitAt (bit s) j=_
    rw [hside]
  have htailRad:rad r₀ u n  ≤  10*v+shift w:=by
    have hh:= (herr n le_rfl).2
    change rad r₀ u n-(R-∑i∈range n,betaMinus w (pick I i))  ≤  shift w at hh
    change r=R-∑i∈range n,betaMinus w (pick I i) at hr
    rw [←hr] at hh
    linarith only [hh,hterm]
  have hL0 : L 0=log r₀:=by simp [L,rad]
  have hLend : L n  ≤  ε*v:=hlogEnd _ (hpos n le_rfl) htailRad
  have hstep (j:ℕ) (hj:j < n):0  ≤  L j-L (j+1)  ∧  L j-L (j+1)  ≤  71/100:=by
    have hj1:j+1 ≤ n:=by omega
    have hnext:=rad_succ r₀ u j
    have hp:0 < u j:=lt_of_lt_of_le (by norm_num) (huLow j hj).1
    have h1:u j  ≤  rad r₀ u (j+1):=by
      have hh:=hdom j hj
      cases he:bitAt e₀ (j+1)  <;> simp [he] at hh  <;> linarith only [hh,hp]
    have hrat1:1  ≤  rad r₀ u j/rad r₀ u (j+1):=(one_le_div (hpos _ hj1)).mpr (by linarith)
    have hrat2:rad r₀ u j/rad r₀ u (j+1)  ≤  2:=(div_le_iff₀ (hpos _ hj1)).mpr (by linarith only [h1,hnext])
    have hlog: L j-L (j+1)=log (rad r₀ u j/rad r₀ u (j+1)):=by
      unfold L
      rw [log_div (hpos _ hj.le).ne' (hpos _ hj1).ne']
    rw [hlog]
    exact ⟨log_nonneg hrat1,(log_le_log (zero_lt_one.trans_le hrat1) hrat2).trans (by
      linarith [log_two_lt_d9])⟩
  have hc:∀j < n,0  ≤  c j:=by
    intro j hj
    exact (show (0:ℝ)  ≤  (1-δ)/2 by linarith).trans (hrate _ (hmem j hj)).2.2.2.1
  have hcmp:∀j < n,0  ≤  L j → weightAt v (L j)-1/v^3  ≤  c j:=by
    intro j hj hL
    have hrad1:1  ≤  rad r₀ u j:=by
      have hh:=exp_le_exp.mpr hL
      rw [exp_zero,show L j=log (rad r₀ u j) by rfl,exp_log (hpos _ hj.le)] at hh
      exact hh
    have hxu:0 < x w (pick I j):=(lt_of_lt_of_le (by norm_num) (hrate _ (hmem j hj)).2.1)
    have hur:u j  ≤  rad r₀ u j:=by linarith only [rad_succ r₀ u j,hpos (j+1) (by omega)]
    exact rate_at_least (by linarith) hxu hrad1 (huLow j hj).2 hur
  have hC' : (∑i∈range n,c i) < lam*v+2*(v/sqrt (log v)):=by
    change C=∑i∈range n,c i at hCeq
    rw [←hCeq]
    exact hC
  obtain ⟨j,hj,hlo,hhi,hdrop,k,hk,hbad⟩:=hd n L c hn (by rw [hL0];exact hlogL)
    (by rw [hL0];exact hlogU) hLend hstep hc hcmp hC'
  let J:Fin (n+1):=⟨j+1,by omega⟩
  have hjn:j+1 ≤ n:=by omega
  have ratio_eq (i:ℕ) (hi:i < n):stateRatio (atTotal h (i+1)).1=rad r₀ u (i+1)/u i:=by
    have hE:u i=gapValue g₀ (atTotal h (i+1))/stateRatio (atTotal h (i+1)).1:=rfl
    rw [hg (i+1) (by omega)] at hE
    have hu0:0 < u i:=lt_of_lt_of_le (by norm_num) (huLow i hi).1
    have hp:=valid_pos (stateRatio_valid (atTotal h (i+1)).1)
    apply (eq_div_iff hu0.ne').mpr
    have hh: u i*stateRatio (atTotal h (i+1)).1=rad r₀ u (i+1):=(eq_div_iff hp.ne').mp hE
    linarith only [hh]
  have hlogCost:L j-L (j+1)=cost (stateRatio (atTotal h (j+1)).1):=by
    unfold L cost
    rw [←log_div (hpos _ hj.le).ne' (hpos _ hjn).ne',ratio_eq j hj]
    have hu0:0 < u j:=lt_of_lt_of_le (by norm_num) (huLow j hj).1
    have hrad:rad r₀ u j=rad r₀ u (j+1)+u j:=by linarith only [rad_succ r₀ u j]
    have hrpos:0 < rad r₀ u (j+1):=hpos _ hjn
    have he:rad r₀ u j/rad r₀ u (j+1)=1+1/(rad r₀ u (j+1)/u j):=by
      rw [hrad,add_div,div_self hrpos.ne']
      congr 1
      field_simp [hrpos.ne',hu0.ne']
    rw [he]
  have hcompact:stateRatio (atTotal h (j+1)).1 ≤ 20/ε:=
    bounded_ratio (valid_pos (stateRatio_valid _)) hε (by change ε/20 ≤ cost (stateRatio (atTotal h (j+1)).1);rw [←hlogCost];exact hdrop)
  have hclock (a:ℕ) (ha:a ≤ n):L a=g₀-(atTotal h a).2:=by
    unfold L
    rw [←hg a ha]
    change log (exp (g₀-(atTotal h a).2))=_
    rw [log_exp]
  have hpclock (a:ℕ) (ha:a ≤ J.val):
      ((histPrefix (Nat.lt_succ_iff.mp J.isLt) h) ⟨a,mem_Iic.mpr ha⟩).2=(atTotal h a).2:=by
    rw [atTotal_eq h (ha.trans (Nat.lt_succ_iff.mp J.isLt))]
    rfl
  refine ⟨J,?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · apply mem_iUnion.mpr ⟨⟨k,mem_Iic.mpr hk⟩,?_⟩
      apply mem_iUnion.mpr ⟨⟨J.val,by simp⟩,?_⟩
      change k ≤ J.val  ∧ 
        ((histPrefix _ h) ⟨k,mem_Iic.mpr hk⟩).2+μ*((J.val-k:ℕ):ℝ)+ε*v < 
          ((histPrefix _ h) ⟨J.val,by simp⟩).2
      refine ⟨hk,?_⟩
      rw [hpclock k hk,hpclock J.val le_rfl]
      have hc1:=hclock k (hk.trans hjn)
      have hc2:=hclock (j+1) hjn
      dsimp [J] at *
      linarith only [hbad,hc1,hc2]
    · change stateRatio (last J.val (histPrefix _ h)).1 ≤ 20/ε
      rw [prefix_last_coord]
      exact hcompact
    · change (199/100:ℝ) ≤ stateRatio (last J.val (histPrefix _ h)).1 ∨ evenFlag (last J.val (histPrefix _ h)).1=false
      rw [prefix_last_coord]
      by_cases he:evenFlag (atTotal h (j+1)).1=false
      · exact Or.inr he
      · left
        have hb:bit (atTotal h (j+1)).1=true:=by
          cases heq:(atTotal h (j+1)).1 with
          | inl t=>rfl
          | inr t=>
            have hz:evenFlag (atTotal h (j+1)).1=false:=by rw [heq];rfl
            exact (he hz).elim
        rw [hbit (j+1) hjn] at hb
        have hstrong:=hdom j hj
        rw [ite_eq_left hb] at hstrong
        rw [ratio_eq j hj]
        apply (le_div_iff₀ (lt_of_lt_of_le (by norm_num) (huLow j hj).1)).mpr
        linarith only [hstrong,(huLow j hj).1]
  · change gapValue g₀ (last n h) ≤ 11*v  ∧  stateRatio (last n h).1 ≤ 20*v
    rw [←atTotal_last, hg n le_rfl]
    refine ⟨by linarith only [htailRad,hσ.2.2.1,hv],?_⟩
    have hn0:0 < n:=by change 0 < I.length;cases I  <;> simp_all
    obtain ⟨i,hi⟩:=Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn0)
    have hii:i < n:=by omega
    have hh:=ratio_eq i hii
    have hi' : i+1=n:=by omega
    rw [hi'] at hh
    rw [hh]
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) (huLow i hii).1)).mpr
    nlinarith only [htailRad,hσ.2.2.1,hv,mul_le_mul_of_nonneg_left (huLow i hii).1 (show 0 ≤ 20*v by positivity)]

#print axioms μ_pos
#print axioms actual_early_cover
end
end DotJac20261227.DayThinEarlyActualCover230
