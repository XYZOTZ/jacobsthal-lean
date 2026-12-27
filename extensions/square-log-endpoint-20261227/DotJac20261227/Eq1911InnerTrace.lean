import DotJac20261227.Eq1911InnerLabelGrid
import DotJac20261227.DayWindowTrace170
import DotJac20261227.DayProductTraceMass170

/-! Actual second-tree trace to the original-grid cylinder family. Every
product includes only new inner primes, with outer selections retained in
states solely to preserve the true sieve and parameter recurrence. -/
namespace DotJac20261227.Eq1911InnerTrace
open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators Topology
open OAI.Erdos970
open ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
open Eq1916WordRows Eq1916DiscreteHarmonic Eq1916LabelFlow Eq1911InnerLabelGrid Eq1911InnerGrid Eq1908SelectedCells Eq1916BinTransfer
open DotJac20261227.DayInnerGrid170 DotJac20261227.DayPathFamilies170 DotJac20261227.DayFirstStop170
open DotJac20261227.DayVisitTrace170 DotJac20261227.DayTracePrefix170 DotJac20261227.DayWindowTrace170
open DotJac20261227.DayScheduledOuter170 DotJac20261227.DayCutoffs170 DotJac20261227.DayProductTraceMass170
noncomputable section
open Classical

lemma follows_disjoint (stop:Stop) (rows:Rows) (hrows:∀ s Q,rows s Q⊆Q)
    (s a:State) (path:List ℕ) (htr:follows stop rows s path a) (hdis:Disjoint s.1 s.2.1) : Disjoint a.1 a.2.1 :=by
  induction path generalizing s a with
  | nil => simpa only [show a=s from htr] using hdis
  | cons p ps ih =>
    apply ih (childState s p) a htr.2.2
    have hpQ:=next_sub rows hrows _ _ _ htr.2.1
    change Disjoint (insert p s.1) (s.2.1.filter (·<p))
    apply Finset.disjoint_left.mpr
    intro q hqa hqQ
    obtain ⟨hqQ,hqp⟩:=mem_filter.mp hqQ
    rcases mem_insert.mp hqa with rfl|hqa
    · exact lt_irrefl _ hqp
    · exact Finset.disjoint_left.mp hdis hqa hqQ

lemma relative_selection (stop:Stop) (rows:Rows) (hrows:∀ s Q,rows s Q⊆Q)
    (s₀ Q₀:Finset ℕ) (e₀:Bool) (path:List ℕ) (a:State)
    (htr:follows stop rows (s₀,Q₀,e₀) path a) (hdis:Disjoint s₀ Q₀) : a.1\s₀=path.toFinset :=by
  have hsel:=follows_selection stop rows (s₀,Q₀,e₀) a path htr
  have hsub:=follows_available stop rows hrows (s₀,Q₀,e₀) a path htr
  rw [hsel]
  ext p
  constructor
  · intro hp
    have h:=mem_sdiff.mp hp
    exact (mem_union.mp h.1).resolve_left h.2
  · intro hp
    exact mem_sdiff.mpr ⟨mem_union_right _ hp,fun hp₀=>Finset.disjoint_left.mp hdis hp₀ (hsub hp)⟩

/-- Prime memberships in the literal original inner interval have the same
strict-left closed-right exponent coordinates used by the harmonic mass. -/
theorem inner_bin_actual {w δ:ℝ} (hw:1<w) {p i:ℕ} (hp:p.Prime) (hb:binInner w δ p i) :
    p∈actualBin w (loExp w δ i) (hiExp w δ i):=by
  have hw0:=zero_lt_one.trans hw
  have hv:=Real.log_pos hw
  have hpl:0<(p:ℝ):=by exact_mod_cast hp.pos
  have ha:0<edge w δ i:=Real.exp_pos _
  have hb':0<edge w δ (i+1):=Real.exp_pos _
  have hbUp:w^(hiExp w δ i)=edge w δ (i+1):=by
    rw [Real.rpow_def_of_pos hw0,hiExp,loExp,mul_comm (Real.log w),div_mul_cancel₀ _ hv.ne',Real.exp_log hb']
  apply mem_filter.mpr
  refine ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor (by rw [hbUp];exact hb.2.2),hp⟩,?_⟩
  change loExp w δ i < Real.log (p:ℝ)/Real.log w ∧ Real.log (p:ℝ)/Real.log w ≤ hiExp w δ i
  exact ⟨div_lt_div_of_pos_right (Real.log_lt_log ha hb.2.1) hv,
    div_le_div_of_nonneg_right (Real.log_le_log hpl hb.2.2) hv.le⟩

/-- Actual no-stop relative trace at a true inner node. The original selected
outer set may be nonempty. The label family counts all short distinct cells. -/
theorem actual_trace_product {w δ R K:ℝ} (hw:1<w) (hg:InnerGridGood w δ)
    (s₀:Finset ℕ) (e₀:Bool) (nFuel:ℕ) (a:State)
    (hdis:Disjoint s₀ (outer ⌊lower w⌋₊ ⌊upper w δ⌋₊))
    (ha:a∈visit (fun _ _=>false)
      (keep (R+∑p∈s₀,(innerTag w δ p-1/w^10)) (1/w^10) (innerTag w δ)) false nFuel s₀
        (outer ⌊lower w⌋₊ ⌊upper w δ⌋₊) e₀)
    (hdist:Set.InjOn (innerIdx w δ) ↑(a.1\s₀))
    (hend:param (R+∑p∈s₀,(innerTag w δ p-1/w^10)) (1/w^10) (innerTag w δ) a.1 a.2.1 a.2.2≤K) :
    (a.1\s₀).card≤nFuel ∧ primeProduct (a.1\s₀)∈innerProducts w δ R K e₀ (a.1\s₀).card :=by
  let all:=outer ⌊lower w⌋₊ ⌊upper w δ⌋₊
  let Γ:=1/w^10
  let l:=innerTag w δ
  let R₀:=R+∑p∈s₀,(l p-Γ)
  let rows:=keep R₀ Γ l
  let stop:Stop:=fun _ _=>false
  let start:State:=(s₀,all,e₀)
  have hrows:∀ s Q,rows s Q⊆Q:=fun _ _=>filter_subset ..
  obtain ⟨path,hFuel,htr,_⟩:=(visit_iff_trace stop rows false nFuel s₀ all e₀ a).mp ha
  have hsel:=relative_selection stop rows hrows s₀ all e₀ path a htr hdis
  have hcard:path.length=(a.1\s₀).card:=by
    rw [hsel,List.toFinset_card_of_nodup (follows_nodup stop rows hrows start a path htr)]
  let f:=pathChoice path
  have hpath:=follows_descending stop rows hrows start a path htr
  have hf:StrictAnti f:=pathChoice_strict path hpath
  have hsub:path.toFinset⊆all:=follows_available stop rows hrows start a path htr
  have hpr (j:Fin path.length):(f j).Prime:=(Nat.mem_primesLE.mp (mem_filter.mp (hsub (pathChoice_mem path j))).1).2
  have hbin (j:Fin path.length):binInner w δ (f j) (innerIdx w δ (f j)):=by
    obtain ⟨hpL,hpU⟩:=mem_filter.mp (hsub (pathChoice_mem path j))
    exact inner_idx_ok (zero_lt_one.trans hw) hg.positive (hpr j) hpU
      ((Nat.le_floor_iff' (hpr j).ne_zero).mp (Nat.mem_primesLE.mp hpL).1)
  let u:InnerWord w δ path.length:=fun j=>⟨innerIdx w δ (f j),(hbin j).1⟩
  have hlabel (j:Fin path.length):loWord u j=l (f j):=rfl
  have hatom (j:Fin path.length):f j∈actualBin w (loWord u j) (hiWord u j):=
    inner_bin_actual hw (hpr j) (hbin j)
  have hd:Function.Injective u:=by
    intro i j hij
    apply hf.injective
    exact hdist (hsel.symm ▸ pathChoice_mem path i) (hsel.symm ▸ pathChoice_mem path j) (congrArg Fin.val hij)
  have hu:StrictAnti u:=by
    intro i j hij
    by_contra! hle
    have hne : (u i:ℕ)≠(u j:ℕ):=fun h=>hd.ne hij.ne (Fin.ext h)
    have hsep:=separated hg (lt_of_le_of_ne hle hne)
    have h1:loWord u i < primeExponent w (f i) ∧ primeExponent w (f i)≤hiWord u i :=(mem_filter.mp (hatom i)).2
    have h2:loWord u j < primeExponent w (f j) ∧ primeExponent w (f j)≤hiWord u j :=(mem_filter.mp (hatom j)).2
    have hp:0<(f j:ℝ):=by exact_mod_cast (hpr j).pos
    have hF:primeExponent w (f j)<primeExponent w (f i):=div_lt_div_of_pos_right
      (Real.log_lt_log hp (by exact_mod_cast hf hij)) (Real.log_pos hw)
    change hiWord u i≤loWord u j at hsep
    linarith
  let q:=fun k=>afterPath start (path.take k)
  let rad:=fun k=>param R₀ Γ l (q k).1 (q k).2.1 (q k).2.2
  have hΓ:w^(-10:ℝ)=Γ:=gamma_eq (zero_lt_one.trans hw)
  have hat (j:Fin path.length):=follows_at stop rows start a path htr j.val j.isLt
  have hfields : ∀ j≤path.length,
      rad j=labelRadius (range j) R (w^(-10:ℝ)) (pad (loWord u)) ∧ (q j).2.2=bitAt e₀ j :=by
    intro j
    induction j with
    | zero=>
      intro _
      constructor
      · simp [rad,q,afterPath,start,param,R₀,labelRadius]
      · rfl
    | succ j ih=>
      intro hj
      let i:Fin path.length:=⟨j,hj⟩
      obtain ⟨hR,hE⟩:=ih (Nat.le_of_succ_le hj)
      have hc:q (j+1)=childState (q j) (f i):=(hat i).2.2
      have hprefix:follows stop rows start (path.take j) (q j):=follows_take stop rows start a path htr j
      have hQ:Disjoint (q j).1 (q j).2.1:=follows_disjoint stop rows hrows start (q j) (path.take j) hprefix hdis
      have hpQ:f i∈(q j).2.1:=next_sub rows hrows _ _ _ (hat i).2.1
      have hnot:f i∉(q j).1:=fun hm=>Finset.disjoint_left.mp hQ hm hpQ
      have hstep:rad (j+1)=rad j-(l (f i)-Γ):=by
        unfold rad
        rw [hc]
        exact param_update R₀ Γ l hnot _ _ _ _
      have hsum:labelRadius (range (j+1)) R (w^(-10:ℝ)) (pad (loWord u))=
          labelRadius (range j) R (w^(-10:ℝ)) (pad (loWord u))-(loWord u i-w^(-10:ℝ)) :=by
        simp only [labelRadius,Finset.sum_range_succ]
        have hp:pad (loWord u) j=loWord u i:=pad_coord _ i
        rw [hp]
        ring
      refine ⟨?_,?_⟩
      · rw [hstep,hR,hsum,hlabel,hΓ]
      · rw [hc]
        change Bool.not ((q j).2.2)=bitAt e₀ (j+1)
        rw [hE,bitAt]
  have hlast:q path.length=a:=by
    dsimp only [q]
    rw [List.take_length]
    exact (follows_end stop rows start a path htr).symm
  have hword:u∈labels w δ R K e₀ path.length:=by
    apply mem_filter.mpr
    refine ⟨mem_univ _,hu,?_,?_⟩
    · intro j hj he
      let i:Fin path.length:=⟨j,hj⟩
      obtain ⟨hR,hE⟩:=hfields j hj.le
      have hp: f i∈nextRows rows (q j).1 (q j).2.1 (q j).2.2:=(hat i).2.1
      rw [hE,he] at hp
      change f i∈rows (q j).1 (q j).2.1 at hp
      have hm:3*l (f i)-Γ/2≤param R₀ Γ l (q j).1 (q j).2.1 false:=(mem_filter.mp hp).2
      have hp':pad (loWord u) j=loWord u i:=pad_coord _ i
      rw [hp',hlabel,←hR,hΓ]
      exact hm
    · have hr:= (hfields path.length le_rfl).1
      rw [←hr]
      unfold rad
      rw [hlast]
      exact hend
  have hp:=pathChoice_product path hpath
  have hprod:(∏ j,f j) = primeProduct (a.1\s₀):=by rw [primeProduct,hsel]; exact hp
  have hm:(∏j,f j)∈innerProducts w δ R K e₀ path.length:=by
    unfold innerProducts Eq1911InnerGrid.products
    exact mem_image.mpr ⟨f,mem_biUnion.mpr ⟨u,hword,Fintype.mem_piFinset.mpr hatom⟩,rfl⟩
  rw [hprod,hcard] at hm
  exact ⟨by simpa only [←hcard] using hFuel,hm⟩

end
end DotJac20261227.Eq1911InnerTrace
