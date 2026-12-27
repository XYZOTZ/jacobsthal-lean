import DotJac20261227.DayThinEarlyActualCover230
import DotJac20261227.DayThinTestingLeaves230

open Real Filter Finset Set MeasureTheory ProbabilityTheory JacobsthalQueue.FinalBridge226
open scoped Topology ENNReal ProbabilityTheory BigOperators
namespace DotJac20261227.DayThinEarlyUnion230
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open FiniteHistoryTransport FinitePathMeasures FinitePathGeometry TransitionKernels
open HarmonicWeightKernel ArrivalKernelGeometry RegeneratingInverseBands
open DotJac20261227.DayThinActualRetention230 DotJac20261227.DayThinBetaRectangle230
open DotJac20261227.DayThinBetaWalkFields230 DotJac20261227.DayThinBetaIntervals230
open DotJac20261227.DayThinEarlyActualCover230 DotJac20261227.DayEarlyBadPrefix230 DotJac20261227.DayThinEarlyScales230
open DotJac20261227.DayThinTestingLeaves230 DotJac20261227.Eq1916WordRows
open DotJac20261227.Eq1916PathCells DotJac20261227.Eq1916WeightedCut
open DotJac20261227.Eq1916PrefixTail DotJac20261227.Eq1916TailTransfer
open DotJac20261227.Eq1906PinnedWeights DotJac20261227.MorningBetaMesh170
noncomputable section
open Classical

/-- True source root of the inner testing path law, with its exact
cutoff ratio, constructed rather than postulated. -/
theorem actual_test_root {w δ R:ℝ} (hv:0  <  log w) (hσ:0  <  shift w)
    (e₀:Bool) (hroot:if e₀ then 2*cutoffBeta w δ   ≤   R else cutoffBeta w δ   ≤   R) :
    ∃ s:State,bit s=e₀  ∧ 
      currentExponent (log (R+shift w)) (s,0)=cutoffBeta w δ  ∧ 
      (if evenFlag s then (199/100:ℝ)   ≤   stateRatio s else (99/100:ℝ)   ≤   stateRatio s) := by
  let B:=cutoffBeta w δ
  let r₀:=R+shift w
  have hB:0 < B:=one_div_pos.mpr (mul_pos (mul_pos E_pos hv) (sourceV_pos _))
  cases e₀ with
  | false =>
    have hR:B   ≤   R:=hroot
    have hr:0 < r₀:=by dsimp [r₀];linarith
    have hratio:1   ≤   r₀/B:=(one_le_div hB).mpr (by dsimp [r₀];linarith)
    let s:OddState:=⟨r₀/B,by linarith only [hratio]⟩
    refine ⟨Sum.inr s,rfl,?_,by change (99/100:ℝ)   ≤   r₀/B;linarith⟩
    change exp (log r₀-0)/(r₀/B)=B
    rw [sub_zero,exp_log hr]
    field_simp [hB.ne',hr.ne']
  | true =>
    have hR:2*B   ≤   R:=hroot
    have hr:0 < r₀:=by dsimp [r₀];linarith
    have hratio:2   ≤   r₀/B:=(le_div_iff₀ hB).mpr (by dsimp [r₀];linarith)
    let s:EvenState:=⟨r₀/B,by linarith only [hratio]⟩
    refine ⟨Sum.inl s,rfl,?_,by change (199/100:ℝ)   ≤   r₀/B;linarith⟩
    change exp (log r₀-0)/(r₀/B)=B
    rw [sub_zero,exp_log hr]
    field_simp [hB.ne',hr.ne']

/-- A row of two different actual source prime lists separates at some
coordinate because the true Euler intervals are disjoint in their interiors. -/
theorem beta_cells_separated {w g:ℝ} (hv:0  <  log w) {n:ℕ}
    {I J:List ℕ} (hI:I.length=n) (hJ:J.length=n) (hne:I≠J) :
    ∃j < n,Disjoint (cells g (lower w I) (upper w I) j)
      (cells g (lower w J) (upper w J) j) := by
  have hd:∃j < n,pick I j≠pick J j:=by
    by_contra! h
    apply hne
    apply List.ext_getElem
    · exact hI.trans hJ.symm
    · intro j hi hj
      simpa only [pick_valid hi,pick_valid hj] using h j (by omega)
  obtain ⟨j,hj,hneq⟩:=hd
  refine ⟨j,hj,Set.disjoint_left.mpr ?_⟩
  intro x hx hy
  change currentExponent g x ∈ Ioc (lower w I j) (upper w I j) at hx
  change currentExponent g x ∈ Ioc (lower w J j) (upper w J j) at hy
  rcases lt_or_gt_of_ne hneq with hlt|hlt
  · have hh:=beta_interval_order hv hlt
    change upper w I j   ≤   lower w J j at hh
    linarith only [hh,hx.2,hy.1]
  · have hh:=beta_interval_order hv hlt
    change upper w J j   ≤   lower w I j at hh
    linarith only [hh,hy.2,hx.1]

/-- The literal fixed-length early terminal family is a disjoint union
of actual beta rectangles, each paying at least its true prime weight.
The a.e. coverage uses the actual source rate and actual cost clock. -/
theorem early_length_mass {δ lam ε:ℝ}
    (hδ:0  <  δ) (hδ1:δ  <  1) (hε:0  <  ε) (hεd:2*ε  <  δ)
    (hSlack:μ*lam+5*ε  <  δ-δ^2/2) :
    ∃ c C:ℝ,0 < c  ∧  0  ≤  C  ∧  ∀ᶠ w:ℝ in atTop,∀ R:ℝ,∀ e₀:Bool,
      (4/5:ℝ)*w^δ   ≤   R→R   ≤   2*w^δ*(log w)^2→
      (if e₀ then 2*cutoffBeta w δ   ≤   R else cutoffBeta w δ   ≤   R)→
      ∀n:ℕ,0 < n→n < height w→
      (∑I∈terminalAt w δ R lam e₀ n,pathWeight I)   ≤  
        ((n:ℝ)+1)*(upperWeight/lowerWeight (20/ε))*
          ((4*(height w:ℝ)+1)*(11*log w/(R+shift w))^2*(20*log w))*
          (C*exp (-c*log w)) := by
  obtain ⟨c,C,hc,hC,hprob⟩:=actual_bad_harmonic_tail ε hε
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [tendsto_log_atTop.eventually hprob,actual_rectangle hδ,
    actual_early_cover hδ hδ1 hε hεd hSlack,uniform_shift_budget,
    actual_log_scales hδ hε,tendsto_log_atTop.eventually_ge_atTop (10:ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (1:ℝ)] with w hp hm hcvr hs hsc hv hl
  intro R e₀ hRl hRu hroot n hn hnh
  let v:=log w
  let r₀:=R+shift w
  let g:=log r₀
  let F:=terminalAt w δ R lam e₀ n
  have hv0:0 < v:=by change 10  ≤  v at hv;linarith
  obtain ⟨s,hside,hcut,hrootRange⟩:=actual_test_root hv0 hs.1 e₀ hroot
  have hr₀:0 < r₀:=(hsc R hRl hRu).1
  let root:Hist CostState 0:=fun _=>(s,0)
  let A (I:List ℕ):=cells g (lower w I) (upper w I)
  let law:=pathKernel harmonicKernel n root
  let U:Set (Hist CostState n):=⋃I∈F,word (A I) n
  have hpath (I:List ℕ) (hI:I∈F):I.length=n  ∧  ∃ (r b C:ℝ) (e:Bool),
      ActualWalk w δ R lam e₀ I r b C e  ∧  r  ≤  10*v  ∧  C < lam*v+2*parameterA w:=by
    obtain ⟨hlen,r,b,C,e,hp',htr⟩:=terminalAt_iff.mp hI
    rcases htr with he|h'
    · exact (ne_of_lt hnh he).elim
    · exact ⟨hlen,r,b,C,e,hp',h'⟩
  have hsep (I:List ℕ) (hI:I∈F) (J:List ℕ) (hJ:J∈F) (hne:I≠J):
      ∃j < n,Disjoint (A I j) (A J j):=
    beta_cells_separated hv0 (hpath I hI).1 (hpath J hJ).1 hne
  have hmass (I:List ℕ) (hI:I∈F):ENNReal.ofReal (pathWeight I)  ≤  law (word (A I) n):=by
    obtain ⟨hlen,r,b,C,e,hwalk,ht,htc⟩:=hpath I hI
    have hne:I≠[]:=by intro he;subst I;simp at hlen;omega
    have hmb:= (hm R lam e₀ I r b C e hwalk hne s hside hcut hr₀).2
    unfold pathWeight
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _=>by positivity)]
    change _  ≤  pathKernel harmonicKernel n root (word (A I) n)
    rw [←hlen]
    exact hmb
  have hsum : ENNReal.ofReal (∑I∈F,pathWeight I)  ≤  law U:=by
    change _  ≤  law (⋃I∈F,word (A I) n)
    rw [disjoint_word_union law F A (fun I _ j=>cells_meas _ _ _ _) hsep,
      ENNReal.ofReal_sum_of_nonneg (fun I _=>pathWeight_nonneg I)]
    exact sum_le_sum hmass
  have hcov1 : ∀ I∈F,∀ᵐ h∂law,h∈word (A I) n→∃j:Fin (n+1),
      histPrefix (Nat.lt_succ_iff.mp j.isLt) h ∈ compactBad j.val v ε (20/ε)  ∧ 
      last n h∈terminal g (11*v) (20*v):=by
    intro I hI
    obtain ⟨hlen,r,b,C,e,hwalk,ht,htc⟩:=hpath I hI
    have hne:I≠[]:=by intro he;subst I;simp at hlen;omega
    change ∀ᵐ h∂pathKernel harmonicKernel n root,_
    rw [←hlen]
    exact hcvr R e₀ I r b C e hwalk hne hRl hRu hroot ht htc s hside hcut
  have hcovAll:∀ᵐ h∂law,∀I:F,h∈word (A I) n→∃j:Fin (n+1),
      histPrefix (Nat.lt_succ_iff.mp j.isLt) h∈compactBad j.val v ε (20/ε)  ∧ 
      last n h∈terminal g (11*v) (20*v):=by
    simp only [ae_all_iff]
    exact fun I=>hcov1 I I.property
  have hcov:∀ᵐ h∂law,h∈U→∃j:Fin (n+1),
      histPrefix (Nat.lt_succ_iff.mp j.isLt) h∈compactBad j.val v ε (20/ε)  ∧ 
      last n h∈terminal g (11*v) (20*v):=by
    filter_upwards [hcovAll] with h hh
    intro hU
    obtain ⟨I,hI⟩:=mem_iUnion.mp hU
    obtain ⟨hmem,hwrd⟩:=mem_iUnion.mp hI
    exact hh ⟨I,hmem⟩ hwrd
  have hN : (height w:ℝ)  ≤  100*v+1:=(A_bounds hv hl).2.2.trans (by linarith)
  have hB:=hp s r₀ (11*v) (20*v) (20/ε) hr₀ (by linarith) hrootRange n (height w) hnh.le hN U hcov
  have hfinal:=hsum.trans hB
  have hL:0<lowerWeight (20/ε):=lowerWeight_pos _
  have hU:0 ≤ upperWeight:=(phi_pos false 1).le.trans (phi_upper false 1 (by norm_num))
  have hcoef:0 ≤ upperWeight/lowerWeight (20/ε)*
      ((4*(height w:ℝ)+1)*(11*v/r₀)^2*(20*v)):=by positivity
  have hNat : (↑(n+1):ℝ≥0∞)=ENNReal.ofReal ((n+1:ℕ):ℝ):=by simp only [ENNReal.ofReal_natCast]
  rw [hNat,←ENNReal.ofReal_mul (by positivity : 0 ≤ ((n+1:ℕ):ℝ)),
      ←ENNReal.ofReal_mul (mul_nonneg (by positivity : 0 ≤ ((n+1:ℕ):ℝ)) hcoef)] at hfinal
  have hrhs : 0 ≤ ((n+1:ℕ):ℝ)*(upperWeight/lowerWeight (20/ε)*
      ((4*(height w:ℝ)+1)*(11*v/r₀)^2*(20*v)))*(C*exp (-c*v)):=by positivity
  have hreal:=(ENNReal.ofReal_le_ofReal_iff hrhs).mp hfinal
  simpa only [F,v,r₀,Nat.cast_add,Nat.cast_one,mul_assoc] using hreal
#print axioms actual_test_root
#print axioms beta_cells_separated
#print axioms early_length_mass
end
end DotJac20261227.DayThinEarlyUnion230
