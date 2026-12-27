import DotJac20261227.Eq1909RepeatedWeights
import DotJac20261227.Eq1908GridAlignment
import DotJac20261227.DayInnerGrid170
import DotJac20261227.DayInnerRelative170

namespace DotJac20261227.Eq1909ActualResiduals
open Set Finset Filter Real
open scoped BigOperators Topology
open OAI.Erdos970 ErdosPrimeInputs.HarmonicPrimeMeasure
open DotJac20261227.Eq1907LongWeights DotJac20261227.Eq1909RepeatedWeights
open DotJac20261227.Eq1908SelectedCells DotJac20261227.Eq1908GridAlignment
open DotJac20261227.DayCutoffs170 DotJac20261227.DayPathFamilies170
open DotJac20261227.DayFirstStop170 DotJac20261227.DayInnerRelative170
noncomputable section
open Classical

/-- The exact original half-open prime interval is the analytic mass bin,
with both real-to-natural cutoff comparisons proved. -/
theorem actual_bin_mem {w:ℝ} (hw:1<w) (a b:ℝ) (p:ℕ) :
    p∈actualBin w a b ↔ p.Prime ∧ w^a<(p:ℝ) ∧ (p:ℝ)≤w^b := by
  have hw0:=zero_lt_one.trans hw
  have hv:=Real.log_pos hw
  constructor
  · intro h
    obtain ⟨hmem,hguard⟩:=mem_filter.mp h
    have hp:Nat.Prime p:=(Nat.mem_primesLE.mp hmem).2
    have hpos:0<(p:ℝ):=by exact_mod_cast hp.pos
    change a<Real.log (p:ℝ)/Real.log w ∧ Real.log (p:ℝ)/Real.log w≤b at hguard
    refine ⟨hp,?_,?_⟩
    · apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hw0 _) hpos).mp
      rw [Real.log_rpow hw0]
      nlinarith [(lt_div_iff₀ hv).mp hguard.1]
    · apply (Real.log_le_log_iff hpos (Real.rpow_pos_of_pos hw0 _)).mp
      rw [Real.log_rpow hw0]
      nlinarith [(div_le_iff₀ hv).mp hguard.2]
  · rintro ⟨hp,hl,hu⟩
    have hp0:0<(p:ℝ):=by exact_mod_cast hp.pos
    apply mem_filter.mpr
    refine ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hu,hp⟩,?_⟩
    change a<Real.log (p:ℝ)/Real.log w ∧ Real.log (p:ℝ)/Real.log w≤b
    have hl':=Real.log_lt_log (Real.rpow_pos_of_pos hw0 _) hl
    have hu':=Real.log_le_log hp0 hu
    rw [Real.log_rpow hw0] at hl' hu'
    exact ⟨(lt_div_iff₀ hv).mpr (by nlinarith),(div_le_iff₀ hv).mpr (by nlinarith)⟩

theorem outer_eq_actual_bin {w:ℝ} (hw:1<w) (a b:ℝ):
    outer ⌊w^a⌋₊ ⌊w^b⌋₊=actualBin w a b := by
  ext p
  rw [actual_bin_mem hw]
  constructor
  · intro h
    obtain ⟨hp,hlo⟩:=mem_filter.mp h
    obtain ⟨hu,hpr⟩:=Nat.mem_primesLE.mp hp
    refine ⟨hpr,?_,(Nat.le_floor_iff' hpr.ne_zero).mp hu⟩
    by_contra! h
    exact (not_le_of_gt hlo) ((Nat.le_floor_iff' hpr.ne_zero).mpr h)
  · rintro ⟨hpr,hlo,hu⟩
    apply mem_filter.mpr
    refine ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hu,hpr⟩,?_⟩
    by_contra! h
    exact (not_lt_of_ge ((Nat.le_floor_iff' hpr.ne_zero).mp h)) hlo

def outerPool (w δ:ℝ):Finset ℕ:=
  outer ⌊DaySourceGrid170.cutoff w δ⌋₊ ⌊Real.exp w⌋₊
def innerPool (w δ:ℝ):Finset ℕ:=
  outer ⌊DayInnerGrid170.lower w⌋₊ ⌊DayInnerGrid170.upper w δ⌋₊
def innerA (w δ:ℝ) (i:ℕ):ℝ:=Real.log (DayInnerGrid170.edge w δ i)/Real.log w
def innerB (w δ:ℝ) (i:ℕ):ℝ:=innerA w δ (i+1)

open DotJac20261227.Eq1908OriginalGrid in
/-- The actual outer pool, original numbered grid, endpoint widths,
left cutoff, and label-membership all hold simultaneously eventually. -/
theorem outer_actual_pool {δ:ℝ} (hδ:0<δ) (hδ1:δ<1):
    ∀ᶠ w:ℝ in atTop,
      1≤w^δ ∧ w^δ≤w/Real.log w ∧ outerPool w δ⊆actualBin w (w^δ) (w/Real.log w) ∧
      ∀p∈outerPool w δ,
        let i:=DaySourceGrid170.idx w δ p
        let a:=lower w (w^δ) i
        let b:=upper w (w^δ) i
        (w^δ≤a ∨ (Real.log w)^4≤a) ∧ a≤b ∧
        w^(-20:ℝ)/2≤(b-a)*Real.log w ∧ (b-a)*Real.log w≤w^(-20:ℝ) ∧
        b*Real.log w≤w ∧ p∈actualBin w a b := by
  filter_upwards [gap_eventually hδ1,eventually_gt_atTop (1:ℝ)] with w hgap hw
  have hw0:=zero_lt_one.trans hw
  have hv:=Real.log_pos hw
  have hD:1≤w^δ:=Real.one_le_rpow hw.le hδ.le
  have hDb:w^δ≤w/Real.log w:=(le_div_iff₀ hv).mpr (by linarith [Real.rpow_pos_of_pos hw0 (-20:ℝ)])
  have hexp:w^(w/Real.log w)=Real.exp w:=by
    rw [Real.rpow_def_of_pos hw0]
    congr 1
    field_simp [hv.ne']
  have hQ:outerPool w δ=actualBin w (w^δ) (w/Real.log w):=by
    rw [←outer_eq_actual_bin hw,hexp]
    unfold outerPool
    rw [DaySourceGrid170.edge_zero _ _ hw0]
  have hn:0<MorningEqualLogBins170.count w δ:=by
    rw [←count_eq hw0]
    exact_mod_cast (step_bounds hw hgap).1
  refine ⟨hD,hDb,hQ.le,?_⟩
  intro p hp
  have hh:p∈outer ⌊DaySourceGrid170.cutoff w δ⌋₊ ⌊Real.exp w⌋₊:=hp
  obtain ⟨hp',hlp⟩:=mem_filter.mp hh
  obtain ⟨hup,hpr⟩:=Nat.mem_primesLE.mp hp'
  have hbin:=DaySourceGrid170.idx_matches hpr hn hlp ((Nat.le_floor_iff' hpr.ne_zero).mp hup)
  let i:Fin (segments w (w^δ)):=⟨DaySourceGrid170.idx w δ p,by rw [count_eq hw0]; exact hbin.1⟩
  obtain ⟨ha,hab,hmin,hmax,hend⟩:=cells_fit hw hgap i
  refine ⟨Or.inl ha,hab,hmin,hmax,hend,?_⟩
  exact (actual_bin_iff hw _ _).mpr ⟨hpr,hbin.2.1,hbin.2.2⟩

/-- Inner actual ordered mesh: the genuine (log w)^4 lower cutoff,
not the exterior w^δ, with every original numbered cell meeting the PNT
width requirements and actual prime membership. -/
theorem inner_actual_pool {δ:ℝ} (hδ:0<δ) (hδ1:δ<1):
    ∀ᶠ w:ℝ in atTop,
      1≤(Real.log w)^4 ∧ (Real.log w)^4≤w^δ ∧ w^δ≤w/Real.log w ∧
      innerPool w δ⊆actualBin w ((Real.log w)^4) (w^δ) ∧
      ∀ p∈innerPool w δ,
        let i:=DayInnerGrid170.innerIdx w δ p
        let a:=innerA w δ i
        let b:=innerB w δ i
        (w^δ≤a ∨ (Real.log w)^4≤a) ∧ a≤b ∧
        w^(-20:ℝ)/2≤(b-a)*Real.log w ∧ (b-a)*Real.log w≤w^(-20:ℝ) ∧
        b*Real.log w≤w ∧ p∈actualBin w a b := by
  filter_upwards [DayInnerGrid170.inner_grid_eventually hδ,
    Eq1908OriginalGrid.gap_eventually hδ1,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ)] with w hg hgap hw hv1
  have hw0:=zero_lt_one.trans hw
  have hv:=Real.log_pos hw
  have hD0:1≤(Real.log w)^4:=one_le_pow₀ hv1
  have hdd:(Real.log w)^4≤w^δ:=by
    have he:=Real.log_le_log (Real.rpow_pos_of_pos hw0 ((Real.log w)^4)) hg.2.1
    change Real.log (w^((Real.log w)^4:ℝ))≤Real.log (w^(w^δ)) at he
    rw [Real.log_rpow hw0,Real.log_rpow hw0] at he
    exact le_of_mul_le_mul_right he hv
  have hDb:w^δ≤w/Real.log w:=(le_div_iff₀ hv).mpr (by linarith [Real.rpow_pos_of_pos hw0 (-20:ℝ)])
  have hQ:innerPool w δ=actualBin w ((Real.log w)^4) (w^δ):=outer_eq_actual_bin hw _ _
  refine ⟨hD0,hdd,hDb,hQ.le,?_⟩
  intro p hp
  have hh:p∈outer ⌊DayInnerGrid170.lower w⌋₊ ⌊DayInnerGrid170.upper w δ⌋₊:=hp
  obtain ⟨hp',hlp⟩:=mem_filter.mp hh
  obtain ⟨hup,hpr⟩:=Nat.mem_primesLE.mp hp'
  have hbin:=DayInnerGrid170.inner_idx_ok hw0 hg.1 hpr hlp ((Nat.le_floor_iff' hpr.ne_zero).mp hup)
  let i:=DayInnerGrid170.innerIdx w δ p
  let a:=innerA w δ i
  let b:=innerB w δ i
  obtain ⟨hpos,hlo,hhi,hal⟩:=hg.2.2 i hbin.1
  have ha: (Real.log w)^4≤a:=hal
  have hdiff:(b-a)*Real.log w=log (DayInnerGrid170.edge w δ (i+1))-log (DayInnerGrid170.edge w δ i):=by
    dsimp [a,b,innerA,innerB]
    field_simp [hv.ne']
  have hmin:w^(-20:ℝ)/2≤(b-a)*Real.log w:=by
    rw [hdiff,xi_eq hw0]
    calc
      _=1/(2*w^20) := by ring
      _≤_:=hlo
  have hmax:(b-a)*Real.log w≤w^(-20:ℝ):=by rw [hdiff,xi_eq hw0];exact hhi
  have hab:a≤b:=by
    have hh:0≤(b-a)*Real.log w:=(by positivity : 0≤w^(-20:ℝ)/2).trans hmin
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hh hv)
  have hs:0≤DayInnerGrid170.step w δ:=by
    have he:log (DayInnerGrid170.edge w δ (i+1))-log (DayInnerGrid170.edge w δ i)=DayInnerGrid170.step w δ:=by
      simp only [DayInnerGrid170.edge,log_exp,Nat.cast_add,Nat.cast_one]
      ring
    rw [he] at hlo
    exact (by positivity : (0:ℝ)≤1/(2*w^20)).trans hlo
  have hend:b*Real.log w≤w:=by
    have hnr:0<(DayInnerGrid170.count w δ:ℝ):=by exact_mod_cast hg.1
    have hi:(i:ℝ)+1≤(DayInnerGrid170.count w δ:ℝ):=by exact_mod_cast Nat.succ_le_of_lt hbin.1
    have hfull:(DayInnerGrid170.count w δ:ℝ)*DayInnerGrid170.step w δ=
        DayInnerGrid170.highLog w δ-DayInnerGrid170.lowLog w:=by
      unfold DayInnerGrid170.step
      field_simp
    have h1:log (DayInnerGrid170.edge w δ (i+1))≤DayInnerGrid170.highLog w δ:=by
      simp only [DayInnerGrid170.edge,log_exp,Nat.cast_add,Nat.cast_one]
      nlinarith only [mul_le_mul_of_nonneg_right hi hs,hfull]
    have h2:DayInnerGrid170.highLog w δ≤w:=(le_div_iff₀ hv).mp hDb
    calc
      _ = log (DayInnerGrid170.edge w δ (i+1)) := by
        dsimp [b,innerB,innerA]
        field_simp [hv.ne']
      _ ≤ _:=h1.trans h2
  have hre (j:ℕ):w^(innerA w δ j)=DayInnerGrid170.edge w δ j:=by
    rw [Real.rpow_def_of_pos hw0]
    unfold innerA
    rw [show Real.log w*(Real.log (DayInnerGrid170.edge w δ j)/Real.log w)=Real.log (DayInnerGrid170.edge w δ j) by field_simp [hv.ne']]
    exact Real.exp_log (Real.exp_pos _)
  refine ⟨Or.inr ha,hab,hmin,hmax,hend,?_⟩
  apply (actual_bin_mem hw _ _ _).mpr
  change p.Prime ∧ w^(innerA w δ i)<(p:ℝ) ∧ (p:ℝ)≤w^(innerA w δ (i+1))
  rw [hre,hre]
  exact ⟨hpr,hbin.2.1,hbin.2.2⟩

theorem not_injective_iff (lab:ℕ→ℕ) (S:Finset ℕ):
    ¬Set.InjOn lab ↑S ↔ repeated lab S := by
  constructor
  · intro h
    by_contra hn
    apply h
    intro p hp q hq he
    by_contra hne
    exact hn ⟨p,hp,q,hq,hne,he⟩
  · rintro ⟨p,hp,q,hq,hne,he⟩ hinj
    exact hne (hinj hp hq he)

/-- Actual visit family interface, only counting primes newly selected from
the available pool. The weight is the true raw denominator product and
the rejected predicates are exactly the complements used in shortDistinctLow. -/
theorem visited_residuals
    {w:ℝ} {Q:Finset ℕ} (lab:ℕ→ℕ)
    (hL:∀{ι:Type} (F:Finset ι) (sel:ι→Finset ℕ),
      (∀x∈F,sel x⊆Q) → Set.InjOn sel ↑F →
      (∑x∈F.filter (fun x=>⌈100*Real.log w⌉₊≤(sel x).card),rawWeight (sel x))≤w^(-100:ℝ))
    (hC:∀{ι:Type} (F:Finset ι) (sel:ι→Finset ℕ),
      (∀x∈F,sel x⊆Q) → Set.InjOn sel ↑F →
      (∑x∈F.filter (fun x=>repeated lab (sel x)),rawWeight (sel x))≤6*w^(-17:ℝ))
    (stop:Stop) (rows:Rows) (hrows:∀s P,rows s P⊆P) (term:Bool) (n:ℕ)
    (s₀:Finset ℕ) (e₀:Bool) (hdis:Disjoint s₀ Q) :
    let F:=visit stop rows term n s₀ Q e₀
    (∑x∈F.filter (fun x=>⌈100*Real.log w⌉₊<(x.1\s₀).card),weight (x.1\s₀))≤w^(-100:ℝ) ∧
    (∑x∈F.filter (fun x=>¬Set.InjOn lab ↑(x.1\s₀)),weight (x.1\s₀))≤6*w^(-17:ℝ) := by
  let F:=visit stop rows term n s₀ Q e₀
  let sel:=fun x:State=>x.1\s₀
  have hsub:∀x∈F,sel x⊆Q:=fun x hx=>relative_bounds stop rows hrows term n s₀ Q e₀ hx
  have hinj:Set.InjOn sel ↑F:=relative_selected_inj stop rows hrows term n s₀ Q e₀ hdis
  have hl:=hL F sel hsub hinj
  have hc:=hC F sel hsub hinj
  change (∑x∈F.filter (fun x=>⌈100*Real.log w⌉₊<(sel x).card),rawWeight (sel x))≤_ ∧
    (∑x∈F.filter (fun x=>¬Set.InjOn lab ↑(sel x)),rawWeight (sel x))≤_
  refine ⟨?_,?_⟩
  · apply le_trans ?_ hl
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.le⟩
    · intro x _ _; exact rawWeight_nonneg _
  · convert hc using 2
    ext x
    simp only [mem_filter,not_injective_iff]

/-- Both exceptional outer visit families at the *actual* original outer
pool and mesh, uniformly in stopping/retention strategy and actual fuel. -/
theorem outer_visit_residuals {δ:ℝ} (hδ:0<δ) (hδ1:δ<1):
    ∀ᶠ w:ℝ in atTop,∀stop:Stop,∀rows:Rows,(∀s Q,rows s Q⊆Q)→∀term:Bool,∀n:ℕ,∀e:Bool,
      let F:=visit stop rows term n ∅ (outerPool w δ) e
      (∑x∈F.filter (fun x=>⌈100*Real.log w⌉₊<x.1.card),weight x.1)≤w^(-100:ℝ) ∧
      (∑x∈F.filter (fun x=>¬Set.InjOn (DaySourceGrid170.idx w δ) ↑x.1),weight x.1)≤6*w^(-17:ℝ) := by
  filter_upwards [outer_actual_pool hδ hδ1,actual_long_visited,actual_repeated_visited hδ] with w hpool hL hC
  intro stop rows hrows term n e
  obtain ⟨hu,huv,hsub,hgeom⟩:=hpool
  have hh:=visited_residuals (w:=w) (Q:=outerPool w δ)
    (DaySourceGrid170.idx w δ)
    (hL (w^δ) (w/Real.log w) hu huv le_rfl _ hsub)
    (hC (w^δ) (w/Real.log w) hu huv le_rfl _ hsub _
      (Eq1908OriginalGrid.lower w (w^δ)) (Eq1908OriginalGrid.upper w (w^δ)) hgeom)
    stop rows hrows term n ∅ e (by simp)
  simpa [Finset.sdiff_empty] using hh

/-- The same two genuine residual bounds for the original inner recursion
with an arbitrary disjoint ancestral outer hit set. No outer denominator
is counted a second time. -/
theorem inner_visit_residuals {δ:ℝ} (hδ:0<δ) (hδ1:δ<1):
    ∀ᶠ w:ℝ in atTop,∀stop:Stop,∀rows:Rows,(∀s Q,rows s Q⊆Q)→∀term:Bool,∀n:ℕ,∀s₀:Finset ℕ,∀e:Bool,
      Disjoint s₀ (innerPool w δ) →
      let F:=visit stop rows term n s₀ (innerPool w δ) e
      (∑x∈F.filter (fun x=>⌈100*Real.log w⌉₊<(x.1\s₀).card),weight (x.1\s₀))≤w^(-100:ℝ) ∧
      (∑x∈F.filter (fun x=>¬Set.InjOn (DayInnerGrid170.innerIdx w δ) ↑(x.1\s₀)),weight (x.1\s₀))≤6*w^(-17:ℝ) := by
  filter_upwards [inner_actual_pool hδ hδ1,actual_long_visited,actual_repeated_visited hδ] with w hpool hL hC
  intro stop rows hrows term n s₀ e hdis
  obtain ⟨hu,huv,hv,hsub,hgeom⟩:=hpool
  exact visited_residuals (w:=w) (Q:=innerPool w δ)
    (DayInnerGrid170.innerIdx w δ)
    (hL ((Real.log w)^4) (w^δ) hu huv hv _ hsub)
    (hC ((Real.log w)^4) (w^δ) hu huv hv _ hsub _ (innerA w δ) (innerB w δ) hgeom)
    stop rows hrows term n s₀ e hdis

end
end DotJac20261227.Eq1909ActualResiduals
