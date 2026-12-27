import DotJac20261227.DayCanonicalActualOuterLow1912
import DotJac20261227.DayLowPathGeometry1913
import DotJac20261227.DayWindowTrace170

open Real Filter Finset JacobsthalQueue.FinalBridge226 JacobsthalQueue.Cell
open scoped Topology BigOperators
namespace DotJac20261227.DayCanonicalActualTrace1913
open DotJac20261227.DayThetaStrong1912 DotJac20261227.DayLowPathGeometry1913
open DotJac20261227.DayCanonicalOuterMass1911
open DotJac20261227.DayCanonicalCriticalActual170 DotJac20261227.DayScheduledOuter170
open DotJac20261227.DayPathFamilies170 DotJac20261227.DayFirstStop170
open DotJac20261227.DayVisitTrace170 DotJac20261227.DayTracePrefix170
open DotJac20261227.DayStateSemantics170 DotJac20261227.DayWindowTrace170
open DotJac20261227.DaySourceGrid170 DotJac20261227.DayCutoffs170
open DotJac20261227.DayGenuineRoot170 DotJac20261227.DayWindowRoot170
open DotJac20261227.DayLossScale170 DotJac20261227.MorningEqualLogBins170
open DotJac20261227.CloudCanonicalHighVisitedLoss170
noncomputable section
open Classical

theorem idx_order {w δ : ℝ} {p q : ℕ} (h : 0≤ step w δ)
    (hp : binMatches w δ p (idx w δ p)) (hq : binMatches w δ q (idx w δ q))
    (hle : p≤ q) : idx w δ p≤ idx w δ q := by
  by_contra! hn
  have hh := edges_mono h (Nat.succ_le_of_lt hn)
  have hqp : (p:ℝ)≤ q := by exact_mod_cast hle
  linarith only [hp.2.1,hq.2.2,hh,hqp]

theorem tag_order {w δ : ℝ} {p q : ℕ} (hv : 0< log w) (h : 0≤ step w δ)
    (hp : binMatches w δ p (idx w δ p)) (hq : binMatches w δ q (idx w δ q))
    (hle : p≤ q) : tag w δ p≤ tag w δ q := by
  unfold tag
  apply div_le_div_of_nonneg_right _ hv.le
  apply log_le_log (by unfold edge; positivity)
  exact edges_mono h (idx_order h hp hq hle)

/-- Derive the actual discrete trace's scalar geometry directly from
its finite source tree. The labels are antitone, not independently
postulated; the outgoing representative bound is genuine. -/
theorem actual_trace_geometry {w δ R₁ : ℝ} (hw : 1< w)
    (hg : 0< count w δ ∧ ∀ i< count w δ,0< edge w δ i ∧
      edge w δ (i+1)≤ exp w ∧
      1/(2*w^20)≤ log (edge w δ (i+1))-log (edge w δ i) ∧
      log (edge w δ (i+1))-log (edge w δ i)≤1/w^20)
    (stop : Stop) (a : State) (fuel : ℕ)
    (hroot : sideTheta (999/1000:ℝ) true*(1/(E*log w*V (exp w)))≤ R₁)
    (hcut : ⌊cutoff w δ⌋₊≤⌊exp w⌋₊)
    (cells : Cells E (log w) (1/w^10) (tag w δ) (Nat.primesLE ⌊cutoff w δ⌋₊)
      (outer ⌊cutoff w δ⌋₊ ⌊exp w⌋₊))
    (ha : a∈ visit stop (keep R₁ (1/w^10) (tag w δ)) false fuel ∅
      (outer ⌊cutoff w δ⌋₊ ⌊exp w⌋₊) true) :
    ∃ path : List ℕ, ∃ R x : ℕ→ℝ,
      path.length=a.1.card ∧ path.Pairwise (fun p q=> q< p) ∧ a.1=path.toFinset ∧
      R 0=R₁ ∧ R path.length=param R₁ (1/w^10) (tag w δ) a.1 a.2.1 a.2.2 ∧
      Antitone x ∧ (∀ j (hj : j< path.length),x j=tag w δ path[j]) ∧
      (∀ j≤ path.length,0≤ R j) ∧
      (∀ j< path.length,R (j+1)=R j-(x j-1/w^10)) ∧
      (∀ j< path.length,(48/100:ℝ)*R j≤ R (j+1)) ∧
      (∀ j< path.length,(999/1000:ℝ)*(x j-1/w^10)≤ R (j+1)) := by
  let v:=log w
  have hv : 0< v := log_pos hw
  have hw0 := zero_lt_one.trans hw
  let low:=Nat.primesLE ⌊cutoff w δ⌋₊
  let all:=outer ⌊cutoff w δ⌋₊ ⌊exp w⌋₊
  let l:=tag w δ
  let Γ:=1/w^10
  let rows:=keep R₁ Γ l
  have hΓ : 0≤ Γ := by dsimp [Γ]; positivity
  have hrows : ∀ s Q,rows s Q⊆ Q := fun _ _=> filter_subset ..
  have hcov : low∪all=Nat.primesLE ⌊exp w⌋₊ := cover hcut
  have hpr : ∀ p∈ low∪all,p.Prime := fun p hp=>(Nat.mem_primesLE.mp (hcov ▸ hp)).2
  have hI : ThetaStrong (999/1000:ℝ) E v R₁ Γ l low all ∅ all true := by
    refine ⟨Or.inl rfl,Subset.rfl,Finset.disjoint_empty_left _,?_⟩
    rw [hcov]
    simpa only [param,sum_empty,sub_zero,beta,productV,V,v] using hroot
  obtain ⟨path,hFuel,htr,_⟩ := (visit_iff_trace stop rows false fuel ∅ all true a).mp ha
  have hcard := root_trace_card stop rows hrows all a path htr
  have hsel : a.1=path.toFinset := by simpa using follows_selection stop rows (∅,all,true) a path htr
  have hpath := follows_descending stop rows hrows (∅,all,true) a path htr
  have hsub := follows_available stop rows hrows (∅,all,true) a path htr
  have hbin (p : ℕ) (hp : p∈ path.toFinset) : binMatches w δ p (idx w δ p) := by
    obtain ⟨hup,hlo⟩ := mem_filter.mp (hsub hp)
    have hp' := (Nat.mem_primesLE.mp hup).2
    exact idx_matches hp' hg.1 hlo ((Nat.le_floor_iff' hp'.ne_zero).mp (Nat.mem_primesLE.mp hup).1)
  have hStep : 0≤ step w δ := by
    have hh := (hg.2 0 hg.1).2.2.1
    rw [show log (edge w δ (0+1))-log (edge w δ 0)=step w δ by simp [edge]] at hh
    exact (show 0≤1/(2*w^20) by positivity).trans hh
  let q := fun k => afterPath (∅,all,true) (path.take k)
  let R := fun k => param R₁ Γ l (q k).1 (q k).2.1 (q k).2.2
  let x := fun k => if h : k< path.length then l path[k] else 0
  have hx (j : ℕ) (hj : j< path.length) : x j=l path[j] := by simp [x,hj]
  have hlabel (p : ℕ) (hp : p∈ path.toFinset) : 0≤ l p := by
    -- Every actual left edge lies at or above the positive cutoff.
    have he : edge w δ 0≤ edge w δ (idx w δ p) := edges_mono hStep (Nat.zero_le _)
    have hu : cutoff w δ≤ edge w δ (idx w δ p) := he
    rw [edge_zero w δ hw0] at hu
    have hb : 1≤ w^(w^δ) := one_le_rpow hw.le (rpow_nonneg hw0.le _)
    exact div_nonneg (log_nonneg (hb.trans hu)) hv.le
  have hmon : Antitone x := by
    intro i j hij
    by_cases hi : i< path.length
    · by_cases hj : j< path.length
      · rw [hx i hi,hx j hj]
        apply tag_order hv hStep (hbin _ (List.mem_toFinset.mpr (List.getElem_mem hj)))
          (hbin _ (List.mem_toFinset.mpr (List.getElem_mem hi)))
        rcases eq_or_lt_of_le hij with he|hlt
        · subst j
          exact le_rfl
        · exact (pairwise_index hpath hlt hj).le
      · rw [hx i hi,show x j=0 by simp [x,hj]]
        exact hlabel _ (List.mem_toFinset.mpr (List.getElem_mem hi))
    · have hj : ¬j< path.length := by omega
      simp [x,hi,hj]
  have hvisit (j : ℕ) (hj : j≤ path.length) : q j∈ visit stop rows false fuel ∅ all true := by
    rcases eq_or_lt_of_le hj with he|hlt
    · subst j
      have hq : q path.length=a := by
        dsimp only [q]
        rw [List.take_length]
        exact (follows_end stop rows (∅,all,true) a path htr).symm
      rwa [hq]
    · exact proper_prefix_internal stop rows fuel all a path htr hFuel j hlt
  have hstrong (j : ℕ) (hj : j≤ path.length) :
      ThetaStrong (999/1000:ℝ) E v R₁ Γ l low all (q j).1 (q j).2.1 (q j).2.2 :=
    theta_visit (999/1000) E v R₁ Γ l low all (by norm_num) (by norm_num)
      E_pos hv hpr cells stop false fuel ∅ all true hI (hvisit j hj)
  have hRpos (j : ℕ) (hj : j≤ path.length) : 0≤ R j := by
    have ht := hstrong j hj
    have hpm : ∀ p∈ low∪(q j).2.1,p.Prime := fun p hp=> hpr p (by
      rcases mem_union.mp hp with hp|hp
      · exact mem_union_left _ hp
      · exact mem_union_right _ (ht.2.1 hp))
    have hb : 0< beta E v (low∪(q j).2.1) :=
      one_div_pos.mpr (mul_pos (mul_pos E_pos hv) (product_pos hpm))
    have hcoef : 0≤ sideTheta (999/1000:ℝ) (q j).2.2 := by cases (q j).2.2 <;> norm_num [sideTheta]
    exact (mul_nonneg hcoef hb.le).trans ht.2.2.2
  have hqend : q path.length=a := by
    dsimp only [q]
    rw [List.take_length]
    exact (follows_end stop rows (∅,all,true) a path htr).symm
  have hRend : R path.length=param R₁ Γ l a.1 a.2.1 a.2.2 := by dsimp only [R];rw [hqend]
  have hrecsteps (j : ℕ) (hj : j< path.length) :
      R (j+1)=R j-(x j-Γ) ∧
      (48/100:ℝ)*R j≤ R (j+1) ∧ (999/1000:ℝ)*(x j-Γ)≤ R (j+1) := by
    have hat := follows_at stop rows (∅,all,true) a path htr j hj
    let p:=path[j]
    have hq : q (j+1)=childState (q j) p := hat.2.2
    have hp : p∈ nextRows rows (q j).1 (q j).2.1 (q j).2.2 := hat.2.1
    have hst := hstrong j hj.le
    have hpQ := next_sub rows hrows _ _ _ hp
    have hnot : p∉(q j).1 := fun hh=> disjoint_left.mp hst.2.2.1 hh hpQ
    have hpstep := step_retains E_pos hv hΓ hpr cells hst hp
    have hplow := next_radius_rep E_pos hv hpr cells hst hp
    rw [hx j hj]
    change R (j+1)=R j-(l p-Γ) ∧ _ ∧ _
    dsimp only [R]
    rw [hq]
    exact ⟨param_update R₁ Γ l hnot _ _ _ _,hpstep,hplow⟩
  exact ⟨path,R,x,hcard,hpath,hsel,by simp [R,q,afterPath,param],hRend,hmon,hx,hRpos,
    fun j hj=>(hrecsteps j hj).1,fun j hj=>(hrecsteps j hj).2.1,fun j hj=>(hrecsteps j hj).2.2⟩

#print axioms idx_order
#print axioms tag_order
#print axioms actual_trace_geometry
end
end DotJac20261227.DayCanonicalActualTrace1913
