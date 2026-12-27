import DotJac20261227.CloudCanonicalStopPathMargin177
import DotJac20261227.DayPathSums170

open Finset Real Filter JacobsthalQueue.Cell JacobsthalQueue.FinalBridge226
open scoped BigOperators Topology
namespace DotJac20261227.CloudCanonicalStopScore177
open DotJac20261227.CloudCanonicalStopPathMargin177 DotJac20261227.CloudStopKeys177
open DotJac20261227.CloudStopSwap177 DotJac20261227.CloudStopFollow177
open DotJac20261227.DaySourceGrid170 DotJac20261227.DayStopPolicy177
open DotJac20261227.MorningEqualLogBins170 DotJac20261227.DayPathFamilies170
open DotJac20261227.DayFirstStop170 DotJac20261227.DayStateSemantics170
open DotJac20261227.DayScheduledOuter170 DotJac20261227.DayGenuineRoot170
open DotJac20261227.DayOuterModel170 DotJac20261227.DayOuter1893
open DotJac20261227.DayCutoffs170 DotJac20261227.DayLossScale170
open DotJac20261227.DayCanonicalCriticalActual170 DotJac20261227.DayPathSums170
open DotJac20261227.DayActualMesh170 DotJac20261227.DayRootAssembly170
open DotJac20261227.MorningStopTrace177 DotJac20261227.MorningStopSemantic177
open DotJac20261227.MorningStopBeta177 DotJac20261227.OddPrimeProduct177
noncomputable section
open Classical
set_option maxHeartbeats 2000000

/-- A same-cell replacement of a selected marked prime different from the
least prime keeps the least prime, strict active suffix, true R and type. -/
theorem replaced_state_exact {w δ R₁ Γ:ℝ} {all:Finset ℕ} {a:State} {P p t:ℕ}
    (hA:a.1⊆all) (hp:p∈a.1) (hP:P∈a.1) (hmin:∀ q∈a.1,P≤q)
    (hne:P≠p) (ht:t∈all) (htidx:idx w δ t=idx w δ p)
    (hstep:0≤ step w δ) (hbin:∀ q∈all,binMatches w δ q (idx w δ q))
    (hinj:Set.InjOn (idx w δ) ↑a.1) (he:a.2.2=true) :
    let b:=mappedState all (swapMap p t) a
    b.1=insert t (a.1.erase p) ∧ b.2.1=prBelow all P ∧ b.2.2=true ∧
      param R₁ Γ (tag w δ) b.1 b.2.1 b.2.2=param R₁ Γ (tag w δ) a.1 ∅ true := by
  dsimp only
  let φ:=swapMap p t
  have hm:=swap_shape hA hp ht htidx hstep hbin hinj
  have hPφ:φ P=P:=by simp [φ,swapMap,hne]
  have hP' : P∈a.1.image φ:=mem_image.mpr ⟨P,hP,hPφ⟩
  have hmin' : ∀ q∈a.1.image φ,P≤q:=by
    intro q hq
    obtain ⟨r,hr,rfl⟩:=mem_image.mp hq
    by_contra! hl
    have h:= (hm.order r hr P hP).mp (by change φ r < φ P; rwa [hPφ])
    exact (not_lt_of_ge (hmin r hr)) h
  refine ⟨swap_image_eq hp,below_min hP' hmin',he,?_⟩
  exact mapped_param hm _ _

/-- The exact arithmetic group margin, on the actual same-bin conforming
candidates, becomes nonnegative score on *the precisely corresponding*
first-stopped states in the actual recurrence. The full-bin reference
dominates the conforming-bin reference because omitted terms are nonnegative. -/
theorem true_group_score (Y u zₙ:ℕ) (z δ lam α₁ α₂ α₃ w₀:ℝ) (A:ℕ→ℤ)
    (hv:0<log (log z)) (hstep:0≤ step (log z) δ)
    (hbin:∀ q∈outer u zₙ,binMatches (log z) δ q (idx (log z) δ q))
    {a:State} {P p:ℕ} {f:Fraction} :
    let w:=log z
    let v:=log w
    let all:=outer u zₙ
    let l:=tag w δ
    let R:=param (initial Y lam z) (1/w^10) l
    let records:=primeRecord w δ α₃ Y A
    let stop:=sourceStop Y lam z δ α₁ α₂ α₃ A
    let rows:=keep (initial Y lam z) (1/w^10) l
    let H:=visit stop rows true all.card ∅ all true
    let key:=stopKey w δ records A
    let B:=all.filter (fun t=>idx w δ t=idx w δ p)
    let G:=B.filter (agrees A f)
    let S:=a.1.erase p
    let J:=fun t:ℕ=>(Y:ℝ)/((t:ℝ)*((∏ q∈S,q:ℕ):ℝ))
    let rat:=R a.1 ∅ true / betaMinus v P
    let r:=ref ((Y:ℝ)*V w₀) E v (endpointBeta z w₀) u.primesLE R
    let score:=fun b:State=>(node Y b.1 u.primesLE b.2.1 A:ℝ)-r b.1 b.2.1 b.2.2
    a∈H → P∈a.1 → (∀ t∈a.1,P≤t) → P≠p →
    firstMarked records A a.1 p f → (∀ t∈a.1,agrees A f t) →
    2≤rat → rat≤217/100 →
    (388/10000:ℝ)*primeBase P*(∑ t∈B,J t) ≤
      (∑ t∈G,((nodePopulation Y P (insert t S) A).card:ℝ))-
      ∑ t∈B,(primeBase P*J t)*(2*E*Real.log (rat-1)/rat) →
    0≤∑ b∈H.filter (fun b=>key b=key a),score b := by
  dsimp only
  let w:=log z
  let v:=log w
  let all:=outer u zₙ
  let l:=tag w δ
  let R:=param (initial Y lam z) (1/w^10) l
  let records:=primeRecord w δ α₃ Y A
  let stop:=sourceStop Y lam z δ α₁ α₂ α₃ A
  let rows:=keep (initial Y lam z) (1/w^10) l
  let H:=visit stop rows true all.card ∅ all true
  let key:=stopKey w δ records A
  let B:=all.filter (fun t=>idx w δ t=idx w δ p)
  let G:=B.filter (agrees A f)
  let S:=a.1.erase p
  let J:=fun t:ℕ=>(Y:ℝ)/((t:ℝ)*((∏ q∈S,q:ℕ):ℝ))
  let rat:=R a.1 ∅ true / betaMinus v P
  let r:=ref ((Y:ℝ)*V w₀) E v (endpointBeta z w₀) u.primesLE R
  let score:=fun b:State=>(node Y b.1 u.primesLE b.2.1 A:ℝ)-r b.1 b.2.1 b.2.2
  let φ:=fun t=>mappedState all (swapMap p t) a
  let refTerm:=fun t=>(primeBase P*J t)*(2*E*Real.log (rat-1)/rat)
  let countTerm:=fun t=>((nodePopulation Y P (insert t S) A).card:ℝ)
  intro ha hP hmin hne hfirst hagree hlo hhi hmarg
  change a∈H at ha
  change (388/10000:ℝ)*primeBase P*(∑ t∈B,J t) ≤ (∑ t∈G,countTerm t)-∑ t∈B,refTerm t at hmarg
  change 0≤∑ b∈H.filter (fun b=>key b=key a),score b
  have hrows:∀ s Q,rows s Q⊆Q:=fun _ _=>filter_subset ..
  have hA:a.1⊆all:=(visited_state stop rows hrows true all.card all ha).1
  have hterm:=terminal_halted stop rows all.card ∅ all true ha
  have hsh:sourceShape Y lam z δ α₁ α₂ a.1:=(of_decide_eq_true
    (show decide (sourceShape Y lam z δ α₁ α₂ a.1 ∧ recordOK records A a.1)=true from hterm.2)).1
  have hinj:=hsh.2.2.1
  have hPall:P∈all:=hA hP
  have hFiber:H.filter (fun b=>key b=key a)=G.image φ:=
    actual_terminal_fiber Y lam z δ α₁ α₂ α₃ A all all.card ha hfirst hagree hstep hbin
  have hsep (t:ℕ)(ht:t∈B):t∉S:=distinct_cell_not_fixed hfirst.1 (mem_filter.mp ht).2 hinj
  have hGB:G⊆B:=filter_subset _ _
  have hInj:Set.InjOn φ ↑G:=mapped_selection_inj all G p a hfirst.1 (fun t ht=>hsep t (hGB ht))
  have hFormula (t:ℕ)(ht:t∈G):score (φ t)=countTerm t-refTerm t:=by
    have htB:=hGB ht
    obtain ⟨hs,hQ,he,hR⟩:=replaced_state_exact (R₁:=initial Y lam z) (Γ:=1/w^10)
      hA hfirst.1 hP hmin hne (mem_filter.mp htB).1 (mem_filter.mp htB).2 hstep hbin hinj hterm.1
    change (φ t).1=insert t S at hs
    change (φ t).2.1=prBelow all P at hQ
    change (φ t).2.2=true at he
    change R (φ t).1 (φ t).2.1 (φ t).2.2=R a.1 ∅ true at hR
    have hRat:R (φ t).1 (prBelow all P) true / betaMinus v P=rat:=by rw [←hQ,←he,hR]
    have hband:R (φ t).1 (prBelow all P) true / betaMinus v P≤4:=by
      rw [hRat]
      exact hhi.trans (by norm_num)
    have hr:=reference_eq_stop_population_term Y u zₙ P z w₀ (φ t).1 R hPall hv.ne' hband
    dsimp only at hr
    have hProd:(∏ q∈(φ t).1,(q:ℝ))=(t:ℝ)*((∏ q∈S,q:ℕ):ℝ):=by
      rw [hs,prod_insert (hsep t htB),Nat.cast_prod]
    -- The goal is a score, so rewrite the node and the reference together.
    unfold score countTerm refTerm r
    rw [hQ,he,node_eq_stop_population Y u zₙ P (φ t).1 A hPall,hr,hRat,hProd,hs]
    dsimp [J]
    ring
  have hNonneg (t:ℕ)(_ht:t∈B):0≤refTerm t:=by
    have hrat:0<rat:=by linarith
    have hlog:0≤log (rat-1):=log_nonneg (by linarith : 1≤rat-1)
    exact mul_nonneg (mul_nonneg (primeBase_pos P).le (by dsimp [J];positivity))
      (div_nonneg (mul_nonneg (by unfold E;positivity) hlog) hrat.le)
  have hRef:(∑ t∈G,refTerm t)≤∑ t∈B,refTerm t:=sum_le_sum_of_subset_of_nonneg hGB (fun t ht _=>hNonneg t ht)
  have hPos:0≤(388/10000:ℝ)*primeBase P*(∑ t∈B,J t):=by
    apply mul_nonneg (mul_nonneg (by norm_num) (primeBase_pos P).le)
    apply sum_nonneg
    intro t _
    dsimp [J]
    positivity
  rw [hFiber,sum_image hInj]
  calc
    (0:ℝ)≤(∑ t∈G,countTerm t)-∑ t∈G,refTerm t:=by linarith only [hRef,hPos,hmarg]
    _=∑ t∈G,(countTerm t-refTerm t):=by rw [sum_sub_distrib]
    _=∑ t∈G,score (φ t):=sum_congr rfl (fun t ht=>(hFormula t ht).symm)

/-- The literal first component of actualScore (the source stopping sum
in (1893)) is eventually nonnegative for every residue function. This
is precisely the first conjunct of DayCanonicalExactFinal170.SourceBudgets. -/
theorem actual_stop_budget {d lam δ α₁ α₂ α₃:ℝ}
    (hD:0<d) (hd:0≤δ) (hd1:δ<α₁) (h12:α₁≤α₂) (h23:α₂<α₃) (hδ':δ<1) :
    ∀ᶠ z:ℝ in atTop,∀ A:ℕ→ℕ,
      0≤(actualScore d lam δ z A (sourceStop (Yd d z) lam z δ α₁ α₂ α₃ (fun p=>(A p:ℤ)))).1 := by
  filter_upwards [eventual_actual_path_margin (lam:=lam) hd hd1 h12 h23 hδ',
    tendsto_log_atTop.eventually (eventual_grid hδ'),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_gt_atTop (0:ℝ),
    eventually_gt_atTop (1:ℝ),JacobsthalQueue.square_length_bounds hD] with z hmarg hg hv hz hY
  intro A
  let Y:=Yd d z
  let w:=log z
  let v:=log w
  let w₀:=retained z
  let u:=⌊cutoff w δ⌋₊
  let all:=outer u ⌊z⌋₊
  let l:=tag w δ
  let R:=param (initial Y lam z) (1/w^10) l
  let a:=fun p=>(A p:ℤ)
  let records:=primeRecord w δ α₃ Y a
  let stop:=sourceStop Y lam z δ α₁ α₂ α₃ a
  let rows:=keep (initial Y lam z) (1/w^10) l
  let H:=visit stop rows true all.card ∅ all true
  let key:=stopKey w δ records a
  let r:=ref ((Y:ℝ)*V w₀) E v (endpointBeta z w₀) u.primesLE R
  let score:=fun b:State=>(node Y b.1 u.primesLE b.2.1 a:ℝ)-r b.1 b.2.1 b.2.2
  have hYpos:0<(Y:ℝ):=lt_of_lt_of_le (by positivity : 0<2*z*√z) hY.1
  have hYN:0<Y:=by exact_mod_cast hYpos
  have hstep:0≤ step w δ:=by
    have hlogedge (j:ℕ):log (edge w δ j)=lo w δ+(j:ℝ)*step w δ:=by simp [edge]
    have h:1/(2*w^20)≤log (edge w δ (0+1))-log (edge w δ 0):=(hg.2 0 hg.1).2.2.1
    rw [hlogedge,hlogedge] at h
    norm_num at h
    exact (by positivity : 0≤(w^20)⁻¹*(1/2:ℝ)).trans h
  have hbin (t:ℕ) (ht:t∈all):binMatches w δ t (idx w δ t):=by
    have hh:=mem_filter.mp ht
    obtain ⟨htz,hpr⟩:=Nat.mem_primesLE.mp hh.1
    exact idx_matches hpr hg.1 hh.2 (by rw [show exp w=z from exp_log (by linarith)];exact (Nat.le_floor_iff' hpr.ne_zero).mp htz)
  have hrows:∀ s Q,rows s Q⊆Q:=fun _ _=>filter_subset ..
  unfold actualScore
  rw [stop_sum_eq _ _ _ _ _ _ _ hrows _ _ _ _ (disjoint_empty_left _)]
  change 0≤∑ b∈H,score b
  rw [sum_key_partition H key score]
  apply sum_nonneg
  intro k hk
  obtain ⟨b,hb,rfl⟩:=mem_image.mp hk
  obtain ⟨P,p,f,hP,hmin,hne,hfirst,hagree,hlo,hhi,hmargin⟩:=hmarg Y a hYN b hb
  exact true_group_score Y u ⌊z⌋₊ z δ lam α₁ α₂ α₃ w₀ a hv hstep hbin hb hP hmin hne hfirst hagree hlo hhi hmargin

#print axioms replaced_state_exact
#print axioms true_group_score
#print axioms actual_stop_budget
end
end DotJac20261227.CloudCanonicalStopScore177
