import DotJac20261227.DayThetaStrong1912
import DotJac20261227.DayCanonicalOuterMass1911

open Real Filter Finset JacobsthalQueue.Cell JacobsthalQueue.FinalBridge226
open scoped BigOperators Topology
namespace DotJac20261227.DayCanonicalExactLowRoot1917
open DotJac20261227.DayThetaStrong1912 DotJac20261227.DayVisitTrace170
open DotJac20261227.DayActualMesh170 DotJac20261227.DayOuterTelescope
open DotJac20261227.DayScheduledOuter170 DotJac20261227.DayPathFamilies170
open DotJac20261227.DayFirstStop170 DotJac20261227.DayCutoffs170
open DotJac20261227.DaySourceGrid170 DotJac20261227.DayInnerStrong1912
open DotJac20261227.DayInnerSchedule170 DotJac20261227.DayWindowRoot170
open DotJac20261227.DayLossScale170 DotJac20261227.DayGenuineRoot170
open DotJac20261227.DayRoot170 DotJac20261227.DayCanonicalCriticalActual170
open DotJac20261227.DayCanonicalOuterMass1911
noncomputable section
open Classical

/-- UNTESTED DRAFT. The first actual even->odd step loses at most the
root beta. Independent of any stop discovery or auxiliary sieve count. -/
theorem first_radius_lower (E v R₀ Γ : ℝ) (l : ℕ→ℝ) (low all : Finset ℕ)
    (hE : 0<E) (hv : 0<v)
    (primes : ∀ p∈low∪all,p.Prime)
    (cells : Cells E v Γ l low all) {p : ℕ} (hp : p∈all) :
    R₀-beta E v (low∪all)≤param R₀ Γ l {p} (prBelow all p) false := by
  have cap : coord E v low all p≤beta E v (low∪all) := by
    apply beta_mono hE hv _ primes
    intro q h
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_filter.mp h).1
  have hcell := (cells all (Or.inl rfl) p hp).1
  simp only [param,sum_singleton]
  linarith

/-- An odd retained step establishes the exact factor 2, even if the
incoming odd node did not obey the relaxed or exact radius invariant. -/
theorem odd_child_exact (E v R₀ Γ : ℝ) (l : ℕ→ℝ) (low all : Finset ℕ)
    (hE : 0<E) (hv : 0<v)
    (primes : ∀ p∈low∪all,p.Prime)
    (cells : Cells E v Γ l low all) {s Q : Finset ℕ}
    (hpre : Prefix all Q) (hq : Q⊆all) (hd : Disjoint s Q)
    {p : ℕ} (hp : p∈keep R₀ Γ l s Q) :
    ThetaStrong 1 E v R₀ Γ l low all (insert p s) (prBelow Q p) true := by
  have hpQ := (mem_filter.mp hp).1
  have hpkeep := (mem_filter.mp hp).2
  have pm : ∀ q∈low∪Q,q.Prime := fun q h=>primes q (by
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ h
    · exact mem_union_right _ (hq h))
  obtain ⟨hq',hd'⟩ := general_child hq hd hpQ
  refine ⟨prefix_child hpre hpQ,hq',hd',?_⟩
  have hplus : coord E v low Q p≤coord E v low Q (p+1) := by
    apply beta_mono hE hv
    · intro q h
      rcases mem_union.mp h with h|h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp h).1,
          Nat.lt_succ_of_lt (mem_filter.mp h).2⟩)
    · intro q h
      apply pm q
      rcases mem_union.mp h with h|h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_filter.mp h).1
  have hcell := (cells Q hpre p hpQ).2.2 (param R₀ Γ l s Q false) hpkeep
  have hupdate := param_update R₀ Γ l
    (show p∉s from fun he=>disjoint_left.mp hd he hpQ)
    Q (prBelow Q p) false true
  change (1+1:ℝ)*coord E v low Q p≤param R₀ Γ l (insert p s) (prBelow Q p) true
  rw [hupdate]
  linarith only [hplus,hcell]

/-- Two-step argument for (1917). The input root gap is purely geometric
(the next wrapper proves it at actual moving scales); the genuine visit
can be stopped or un-stopped. No h≤100v, no distinct-cell hypothesis. -/
theorem low_visit_exact (E v R₀ Γ K : ℝ) (l : ℕ→ℝ) (low all : Finset ℕ)
    (hE : 0<E) (hv : 0<v)
    (primes : ∀ p∈low∪all,p.Prime)
    (cells : Cells E v Γ l low all)
    (hgap : K<R₀-beta E v (low∪all)) (stop : Stop) (term : Bool)
    (n : ℕ) {a : State}
    (ha : a∈visit stop (keep R₀ Γ l) term n ∅ all true)
    (hlow : param R₀ Γ l a.1 a.2.1 a.2.2≤K) :
    2≤a.1.card ∧ (if a.2.2 then (2:ℝ) else 1)*beta E v low≤
      param R₀ Γ l a.1 a.2.1 a.2.2 := by
  let rows := keep R₀ Γ l
  have hrows : ∀ s Q,rows s Q⊆Q := fun _ _=>filter_subset .. 
  obtain ⟨path,_hlen,htr,hend⟩ :=
    (visit_iff_trace stop rows term n ∅ all true a).mp ha
  have hcard := root_trace_card stop rows hrows all a path htr
  cases path with
  | nil =>
    have he : a=(∅,all,true) := htr
    subst a
    have hp := beta_positive hE hv primes
    simp only [param,sum_empty,sub_zero] at hlow
    linarith
  | cons p ps =>
    have hp : p∈all := next_sub rows hrows ∅ all true htr.2.1
    let Q₁ := prBelow all p
    let s₁ : State := ({p},Q₁,false)
    have ht₁ : follows stop rows s₁ ps a := by
      simpa only [s₁,Q₁,childState,prBelow,insert_empty,Bool.not_true] using htr.2.2
    cases ps with
    | nil =>
      have he : a=s₁ := ht₁
      subst a
      have hfirst := first_radius_lower E v R₀ Γ l low all hE hv primes cells hp
      change param R₀ Γ l {p} (prBelow all p) false≤K at hlow
      exact (not_le_of_gt (hgap.trans_le hfirst) hlow).elim
    | cons q qs =>
      have hqkeep : q∈keep R₀ Γ l {p} Q₁ := by
        simpa only [available,s₁,rows,nextRows,Bool.false_eq_true,ite_false] using ht₁.2.1
      have hq₁ : Q₁⊆all := filter_subset ..
      have hd₁ : Disjoint ({p}:Finset ℕ) Q₁ := by
        apply disjoint_left.mpr
        intro r hr hQ
        have he : r=p := mem_singleton.mp hr
        subst r
        exact lt_irrefl p (mem_filter.mp hQ).2
      have hpost := odd_child_exact E v R₀ Γ l low all hE hv primes cells
        (prefix_child (Or.inl rfl) hp) hq₁ hd₁ hqkeep
      have ht₂ : follows stop rows (insert q {p},prBelow Q₁ q,true) qs a := by
        simpa only [s₁,Q₁,childState,prBelow,Bool.not_false] using ht₁.2.2
      have hvisit : a∈visit stop rows term qs.length (insert q {p}) (prBelow Q₁ q) true :=
        (visit_iff_trace stop rows term qs.length _ _ true a).mpr ⟨qs,le_rfl,ht₂,hend⟩
      have hbound := theta_visited_radius_lower (1:ℝ) E v R₀ Γ l low all
        (by norm_num) (by norm_num) hE hv primes cells stop term qs.length
        (insert q {p}) (prBelow Q₁ q) true hpost hvisit
      have hlen2 : 2≤a.1.card := by
        rw [←hcard]
        simp
      refine ⟨hlen2,?_⟩
      cases h:a.2.2 <;> norm_num [sideTheta,h] at hbound ⊢ <;> exact hbound

/-- Actual small K is at most B/8 and beta(z) at least B/2, while
the existing root-ratio convergence makes R₁≥1.9 beta(z).
This proves the strict root gap required by the two-step lemma. -/
theorem actual_root_gap {Y : ℝ→ℕ} (hY : Growth Y) (lam δ : ℝ) (hδ : δ<1) :
    ∀ᶠ z : ℝ in atTop,
      (log z)^δ*(log (log z))^2 <
        initial (Y z) lam z-beta E (log (log z)) (Nat.primesLE ⌊z⌋₊) := by
  have hp := (isLittleO_log_rpow_rpow_atTop (3:ℝ)
    (show 0<1-δ by linarith)).bound (show (0:ℝ)<1/8 by norm_num)
  have hratio := DotJac20261227.DayUpper170.root_tends_two hY lam
  filter_upwards [tendsto_log_atTop.eventually hp,
    hratio.eventually_const_lt (show (19/10:ℝ)<2 by norm_num),
    normProduct_limit.eventually_lt_const (show (1:ℝ)<2 by norm_num),
    rate_pos,(tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1]
    with z hp hr hm hz hv
  let w := log z
  let v := log w
  let B := w/v
  let b := beta E v (Nat.primesLE ⌊z⌋₊)
  have hw : 0<w := hz.2.2
  have hv0 : 0<v := by change 1≤v at hv; linarith
  have hb : 0<b := beta_positive E_pos hv0 (fun p hp=>(Nat.mem_primesLE.mp hp).2)
  have hvle : v^3≤(1/8:ℝ)*w^(1-δ) := by
    simpa only [w,v,Function.comp_apply,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,
      rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (show 0≤v^3 by positivity),
      abs_of_pos (rpow_pos_of_pos hw _)] using hp
  have hK : w^δ*v^2≤B/8 := by
    change _≤(w/v)/8
    apply (le_div_iff₀ (show (0:ℝ)<8 by norm_num)).mpr
    apply (le_div_iff₀ hv0).mpr
    calc
      _=8*w^δ*v^3 := by ring
      _≤8*w^δ*((1/8:ℝ)*w^(1-δ)) := mul_le_mul_of_nonneg_left hvle (by positivity)
      _=w := by rw [show 8*w^δ*((1/8:ℝ)*w^(1-δ))=w^δ*w^(1-δ) by ring,
          ←rpow_add hw,show δ+(1-δ)=1 by ring,rpow_one]
  have hbb : B=b*normProduct z := by
    change log z/log (log z)=
      (1/(E*log (log z)*V z))*(E*V z*log z)
    field_simp [hv0.ne',E_pos.ne', (DotJac20261227.DayRootAssembly170.true_product_pos z).ne']
  have hbB : B<2*b := by
    rw [hbb]
    nlinarith only [mul_lt_mul_of_pos_left hm hb]
  have hR : (19/10:ℝ)*b< initial (Y z) lam z := by
    change (19/10:ℝ)< initial (Y z) lam z/b at hr
    exact (lt_div_iff₀ hb).mp hr
  change w^δ*v^2< initial (Y z) lam z-b
  linarith only [hK,hbB,hR,hb]

/-- The precise (1917) even/odd thresholds at every real low outer
visit. This wrapper is uniform for every possible stop rule. -/
theorem actual_low_root_exact {d lam δ : ℝ} (hd : 0<d) (hδ : 0<δ) (hδ' : δ<1) :
    ∀ᶠ z : ℝ in atTop, ∀ stop : Stop, ∀ a∈outerH (Yd d z) lam z δ stop,
      outerR (Yd d z) lam z δ a≤(log z)^δ*(log (log z))^2 →
      2≤a.1.card ∧ (if a.2.2 then (2:ℝ) else 1)*
        beta E (log (log z)) (Nat.primesLE ⌊cutoff (log z) δ⌋₊)≤
        outerR (Yd d z) lam z δ a := by
  have hY := JacobsthalQueue.Canonical226.square_growth hd
  filter_upwards [actual_cells_eventually hδ hδ',actual_root_gap hY lam δ hδ',
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_gt_atTop 0] with z hc hg hv
  intro stop a ha hlow
  let low := Nat.primesLE ⌊cutoff (log z) δ⌋₊
  let all := outer ⌊cutoff (log z) δ⌋₊ ⌊z⌋₊
  have hcover : low∪all=Nat.primesLE ⌊z⌋₊ := DayCutoffs170.cover hc.1
  have hpr : ∀ p∈low∪all,p.Prime := by
    rw [hcover]
    intro p hp
    exact (Nat.mem_primesLE.mp hp).2
  have gap : (log z)^δ*(log (log z))^2 <
      initial (Yd d z) lam z-beta E (log (log z)) (low∪all) := by
    rw [hcover]
    exact hg
  exact low_visit_exact E (log (log z)) (initial (Yd d z) lam z) (1/(log z)^10)
    ((log z)^δ*(log (log z))^2) (tag (log z) δ) low all
    E_pos hv hpr hc.2 gap stop false all.card ha hlow

#print axioms first_radius_lower
#print axioms odd_child_exact
#print axioms low_visit_exact
#print axioms actual_root_gap
#print axioms actual_low_root_exact
end
end DotJac20261227.DayCanonicalExactLowRoot1917




