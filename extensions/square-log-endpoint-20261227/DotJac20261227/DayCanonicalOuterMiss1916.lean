import DotJac20261227.DayCanonicalOuterMass1911

open Finset Filter Real JacobsthalQueue.FinalBridge226
open scoped BigOperators Topology
namespace DotJac20261227.DayCanonicalOuterMiss1916
open DotJac20261227.DayCanonicalOuterMass1911 DotJac20261227.DayWindowTrace170
open DotJac20261227.DayVisitTrace170 DotJac20261227.DayWindowRoot170 DotJac20261227.DayTracePrefix170
open DotJac20261227.DayPathFamilies170 DotJac20261227.DaySourceGrid170
open DotJac20261227.DayFirstStop170 DotJac20261227.DayScheduledOuter170
open DotJac20261227.DayCutoffs170 DotJac20261227.DayCanonicalCriticalActual170
open DotJac20261227.DayProductTraceMass170 DotJac20261227.DayLossScale170
open DotJac20261227.DayGenuineRoot170
open OAI.Erdos970.NumberTheoryLean
noncomputable section
open Classical

/-- A missed marked shape on the *actual* path, not an independent
synthetic sequence. This is only the geometric part of stopping: a
path may contain a marked shape but fail the rational-record test. -/
def noShapeMark (Y : ℕ) (lam z δ a b : ℝ) (stop : Stop)
    (t : DayPathFamilies170.State) : Prop :=
  let w := log z
  let all := outer ⌊cutoff w δ⌋₊ ⌊z⌋₊
  let R₁ := initial Y lam z
  ∀ path : List ℕ, follows stop (keep R₁ (1/w^10) (tag w δ)) (∅,all,true) path t →
    ∀ j : Fin path.length,
    let q := afterPath (∅,all,true) (path.take (j.val+1))
    let l := tag w δ (pathChoice path j)
    ¬(q.2.2=true ∧ w^a≤l ∧ l≤w^b ∧
      206/100≤param R₁ (1/w^10) (tag w δ) q.1 q.2.1 q.2.2/l ∧
      param R₁ (1/w^10) (tag w δ) q.1 q.2.1 q.2.2/l≤216/100)

def missedShort (Y : ℕ) (lam z δ a b : ℝ) (stop : Stop) :=
  (shortDistinctLow Y lam z δ stop).filter (noShapeMark Y lam z δ a b stop)

/-- The fixed-power saving (1916) for the genuine critical sieve family.
All short/distinct low-radius visits missing the geometric marked window
are covered, including later internal nodes in the terminal range. -/
theorem actual_missed_weight {d lam δ al bl a b c : ℝ}
    (hd : 0<d) (hδ : 0<δ) (hδal : δ<al) (halb : al<bl)
    (hba : bl<a) (hab : a<b) (hbc : b<c) (hc : c<1) :
    ∃ ε:ℝ,0<ε ∧ ∀ᶠ z : ℝ in atTop,∀ stop : Stop,
      (∑ t∈missedShort (Yd d z) lam z δ a b stop,weight t.1) ≤
        ((log z)^δ/rootWindow z)^2*(log z)^(-ε:ℝ) := by
  have hδ' : δ<1:=hδal.trans (halb.trans (hba.trans (hab.trans (hbc.trans hc))))
  have hY : Growth (Yd d) := JacobsthalQueue.Canonical226.square_growth hd
  obtain ⟨ε,hε,hm⟩ := DotJac20261227.Eq1916FinalMiss.original_total_missed hδ hδal halb hba hab hbc hc
  refine ⟨ε,hε,?_⟩
  filter_upwards [tendsto_log_atTop.eventually hm,
    tendsto_log_atTop.eventually (DotJac20261227.Eq1908OriginalGrid.gap_eventually hδ'),
    tendsto_log_atTop.eventually (DotJac20261227.MorningEqualLogBins170.eventual_grid hδ'),
    source_window_root hY lam c hc,tendsto_log_atTop.eventually_gt_atTop 1,
    eventually_gt_atTop (1:ℝ)] with z hmain hgap hgrid hroot hw hzp
  intro stop
  let Y := Yd d z
  let w := log z
  let v := log w
  let D := w^δ
  let K := D*v^2
  let R := initial Y lam z
  let B := rootWindow z
  let r := shiftedR Y lam z
  let all := outer ⌊cutoff w δ⌋₊ ⌊z⌋₊
  let rows := keep R (1/w^10) (tag w δ)
  let H := missedShort Y lam z δ a b stop
  have hz : 0<z := zero_lt_one.trans hzp
  have hw0 : 0<w := zero_lt_one.trans hw
  obtain ⟨hrlo,hrhi,hrlarge,hBhalf,hrootEq⟩ := hroot
  let s : FinitePathMeasures.State := Sum.inl
    (⟨shiftedRatio Y lam z,by linarith only [hrlo]⟩ : TransitionKernels.EvenState)
  have hs : DotJac20261227.Eq1916OriginalMass.rootRange s := by
    refine ⟨hrhi,?_⟩
    exact hrlo
  have hpr : ∀ p∈all,p.Prime := fun p hp=>(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hrows : ∀ t Q,rows t Q⊆Q := fun _ _=>filter_subset ..
  have hH : H⊆visit stop rows false all.card ∅ all true := by
    intro t ht
    exact (mem_filter.mp (mem_filter.mp ht).1).1
  let P := DotJac20261227.Eq1916OriginalLabels.actualProducts w D R (w^(-10:ℝ)) K (w^a) (w^b) true
  have hmem : ∀ t∈H,t.1.card≤⌈100*v⌉₊ ∧ primeProduct t.1∈P t.1.card := by
    intro t ht
    obtain ⟨hshort,hmiss⟩ := mem_filter.mp ht
    obtain ⟨hvisit,hsize,hdist,hlow⟩ := mem_filter.mp hshort
    refine ⟨hsize,?_⟩
    have hall : all=outer ⌊cutoff w δ⌋₊ ⌊exp w⌋₊ := by simp only [all,w,exp_log hz]
    obtain ⟨f,u,r',e,htrace,hprod⟩ := internal_as_window_trace (lo:=w^a) (hi:=w^b)
      hw hgrid.1 all hall stop all.card t hvisit hdist hlow hmiss
    have hP := DotJac20261227.Eq1916TrueLeaves.trace_product_mem hw hgap htrace
    simpa only [P,primeProduct,hprod,gamma_eq hw0] using hP
  have hh := actual_weight_le_product_envelope stop rows hrows all all.card ⌈100*v⌉₊ false hpr H hH P hmem
  refine hh.trans ?_
  have hb := hmain R s hs hrlarge hBhalf (le_of_eq hrootEq)
  change (∑ n∈range (⌈100*v⌉₊+1),∑ d∈P n,1/(d:ℝ)) ≤ (D/B)^2*w^(-ε:ℝ) at hb
  exact hb

end
end DotJac20261227.DayCanonicalOuterMiss1916