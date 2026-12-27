import DotJac20261227.Eq1916OriginalUnion
import DotJac20261227.Eq1916ActualCover

/-! §172.2 (1911), all small-R terminal products, not just those missing
an actual stopping window. The empty [1,0] interval deletes the marked
condition logically; this is reflected in terminalLabels_iff below. -/
namespace DotJac20261227.Eq1911AllTerminal
open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators Topology
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open FiniteHistoryTransport FinitePathMeasures FinitePathGeometry TransitionKernels
open HarmonicWeightKernel ArrivalKernelGeometry RegeneratingInverseBands
open Eq1908OriginalGrid Eq1916OriginalLabels Eq1916LabelFlow Eq1916WordRows Eq1916PathCells
open Eq1916DiscreteHarmonic Eq1916AllFields Eq1916AllLinks Eq1916TailTransfer
noncomputable section

def terminalLabels (w D R Γ K : ℝ) (e:Bool) (n:ℕ) :=
  missedLabels w D R Γ K 1 0 e n

def terminalProducts (w D R Γ K : ℝ) (e:Bool) (n:ℕ) :=
  Eq1916OriginalLabels.actualProducts w D R Γ K 1 0 e n

theorem terminalLabels_iff {w D R Γ K:ℝ} {e:Bool} {n:ℕ} {u:Word w D n} :
    u∈terminalLabels w D R Γ K e n ↔ StrictAnti u ∧
      (∀ j:Fin n, parityAt e j.val=false → 3*repr u j-Γ/2 ≤ discrete u R Γ j.val) ∧
      discrete u R Γ n ≤ K := by
  unfold terminalLabels missedLabels
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  constructor
  · rintro ⟨h1,h2,h3,_⟩; exact ⟨h1,h2,h3⟩
  · rintro ⟨h1,h2,h3⟩
    refine ⟨h1,h2,h3,?_⟩
    intro j hm
    linarith only [hm.2.1,hm.2.2.1]

/-- Endpoint-only almost-everywhere coverage. Every legal box has the same
physical radius fields; unlike (1916) there is no compact cut or missed event. -/
theorem terminal_cover {w D R K S:ℝ} (hw:500≤w) (hv:1≤Real.log w)
    (hg:w^(-20:ℝ)≤w-D*Real.log w) (hD:1≤D) (hRK:K<R)
    (hBudget:K+w^(-8:ℝ)≤S*D) {n:ℕ} (hn:n≤⌈100*Real.log w⌉₊)
    (s:State) (r:ℝ) (hr:0<r) (hroot:r=R+w^(-8:ℝ)) :
    let μ:=pathKernel harmonicKernel n (fun _=>(s,0))
    ∀ᵐ h ∂μ,
      h∈Eq1916OriginalUnion.unionLabels (w:=w) (D:=D) R (w^(-10:ℝ)) K 1 0 (Real.log r) (bit s) n →
      last n h∈terminal (Real.log r) (K+w^(-8:ℝ)) S := by
  dsimp only
  let v:=Real.log r
  let root:Hist CostState 0:=fun _=>(s,0)
  have hG0:gapValue v (last 0 root)=r:=by
    change Real.exp (Real.log r-0)=r; simp [Real.exp_log hr]
  filter_upwards [every_fields v root n] with h hf
  intro hh
  obtain ⟨u,hh'⟩:=mem_iUnion.mp hh
  obtain ⟨hu,hword⟩:=mem_iUnion.mp hh'
  let x:Fin n → ℝ:=fun i=>currentExponent v (atTotal h (i.val+1))
  let g:ℕ → ℝ:=fun i=>gapValue v (atTotal h i)
  have hx (i:Fin n):x i ∈ Ioc (repr u i) (upper w D (u i)):=by
    have hm:=mem_word_at _ n h hword i.val i.isLt
    change currentExponent v (atIdx h (i.val+1) i.isLt) ∈ Ioc (pad (repr u) i.val) (pad (fun j=>upper w D (u j)) i.val) at hm
    rw [pad_coord,pad_coord] at hm
    simpa only [x,atTotal_eq h i.isLt] using hm
  have hrep (j:ℕ) (hj:j≤n):g j=radius (before n j) R (w^(-8:ℝ)) x:=by
    rw [show g j=gapValue v (atTotal h j) by rfl,(hf j hj).1,hG0,hroot,radius,sum_before hj]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hin:i<n:=(mem_range.mp hi).trans_le hj
    exact (pad_coord x ⟨i,hin⟩).symm
  have hxD (i:Fin n):D≤x i:=
    ((cells_fit (by linarith : 1<w) hg (u i)).1).trans (hx i).1.le
  have hend:radius (before n n) R (w^(-8:ℝ)) x≤K+w^(-8:ℝ):=
    (Eq1916OriginalPaths.geometry hw hv hg hD hn hu x hx).2.1
  have htermGap:g n≤K+w^(-8:ℝ):=by rw [hrep n le_rfl]; exact hend
  change gapValue v (last n h) ≤ K+w^(-8:ℝ) ∧ stateRatio (last n h).1 ≤ S
  rw [←atTotal_last h]
  refine ⟨htermGap,?_⟩
  by_cases hn':n=0
  · have hstartGap:g 0=r:=by
      change gapValue v (atTotal h 0)=r
      rw [(hf 0 (Nat.zero_le _)).1,hG0,Finset.range_zero,Finset.sum_empty,sub_zero]
    rw [hn',hstartGap] at htermGap
    linarith
  · have hj:n-1<n:=by omega
    let i:Fin n:=⟨n-1,hj⟩
    have hi:i.val+1=n:=by dsimp [i];omega
    have he:D≤currentExponent v (atTotal h n):=by
      simpa only [x,hi] using hxD i
    change D≤g n/stateRatio (atTotal h n).1 at he
    have hp:0<stateRatio (atTotal h n).1:=valid_pos (stateRatio_valid _)
    have hmul:D*stateRatio (atTotal h n).1≤g n:=(le_div_iff₀ hp).mp he
    exact le_of_mul_le_mul_left (hmul.trans (htermGap.trans (by simpa only [mul_comm S D] using hBudget))) (by linarith : 0<D)

/-- Actual full terminal-box mass dominated by the pinned n-step endpoint
integral. The previous root cutoff is the original B=w/log(w). -/
theorem terminal_boxes_le_endpoint {w D R K S:ℝ} (hw:500≤w) (hv:1≤Real.log w)
    (hg:w^(-20:ℝ)≤w-D*Real.log w) (hD:1≤D) (hRK:K<R)
    (hBudget:K+w^(-8:ℝ)≤S*D) {n:ℕ} (hn:n≤⌈100*Real.log w⌉₊)
    (s:State) (r:ℝ) (hr:0<r) (hroot:r=R+w^(-8:ℝ))
    (hb:w/Real.log w≤currentExponent (Real.log r) (s,0)) :
    ENNReal.ofReal (∑ u∈terminalLabels w D R (w^(-10:ℝ)) K (bit s) n,
      ∏ j,(Real.log (upper w D (u j))-Real.log (repr u j))) ≤
      Eq1906Path.rawEndpointMass n (bit s) r (stateRatio s) (K+w^(-8:ℝ)) S := by
  let v:=Real.log r
  let root:Hist CostState 0:=fun _=>(s,0)
  let U:=Eq1916OriginalUnion.unionLabels (w:=w) (D:=D) R (w^(-10:ℝ)) K 1 0 v (bit s) n
  let C:=terminal v (K+w^(-8:ℝ)) S
  have hG0:gapValue v (s,0)=r:=by
    change Real.exp (Real.log r-0)=r; simp [Real.exp_log hr]
  have hu:=Eq1916OriginalUnion.union_mass (K:=K) (lo:=1) (hi:=0) hw hv hg hD hn (bit s) v root (by rw [show last 0 root=(s,0) from rfl,hG0,hroot]) hb rfl
  change pathKernel harmonicKernel n root U = _ at hu
  unfold terminalLabels
  rw [←hu]
  calc
    _ ≤ pathKernel harmonicKernel n root ((last n)⁻¹' C) :=
      measure_mono_ae (terminal_cover hw hv hg hD hRK hBudget hn s r hr hroot)
    _ = (harmonicKernel^n) (s,0) C := by
      rw [←Measure.map_apply (last_measurable n) (terminal_meas _ _ _),pathMeasure_endpoint]
      rfl
    _ = _ := by
      rw [actual_endpoint_mass,hG0]
      cases s <;> rfl

/-- All short terminal products at the original grid, with a constant independent
of the initial ratio. The whole sum over n uses (1906) once, not once per n. -/
theorem actual_terminal_products_sum {δ:ℝ} (hδ:0<δ) (hδ1:δ<1) :
    ∀ᶠ w:ℝ in atTop, ∀ (R K S:ℝ) (s:State) (r:ℝ),
      0<r → r=R+w^(-8:ℝ) → K<R → 1≤S → K+w^(-8:ℝ)≤S*w^δ →
      w/Real.log w≤currentExponent (Real.log r) (s,0) →
      ((199/100:ℝ)≤ stateRatio s ∨ bit s=false) →
      let N:=⌈100*Real.log w⌉₊;
      (∑ n∈range (N+1),∑ d∈terminalProducts w (w^δ) R (w^(-10:ℝ)) K (bit s) n,1/(d:ℝ)) ≤
      Real.exp (101/w)*((4*(N:ℝ)+1)*((K+w^(-8:ℝ))/r)^2*S) := by
  have hl : ∀ᶠ w:ℝ in atTop,1≤Real.log w := (Real.tendsto_log_atTop.eventually_ge_atTop 1)
  filter_upwards [actual_missed_mass hδ hδ1,gap_eventually hδ1,eventually_ge_atTop (500:ℝ),hl] with w hcell hg hw hv
  intro R K S s r hr hroot hRK hS hBudget hb hs
  dsimp only
  let N:=⌈100*Real.log w⌉₊
  let D:=w^δ
  let a (n:ℕ):=∑ d∈terminalProducts w D R (w^(-10:ℝ)) K (bit s) n,1/(d:ℝ)
  let E:=ENNReal.ofReal (Real.exp (101/w))
  let p (n:ℕ):=Eq1906Path.rawEndpointMass n (bit s) r (stateRatio s) (K+w^(-8:ℝ)) S
  have hD:1≤D:=Real.one_le_rpow (by linarith) hδ.le
  have hrow (n:ℕ) (hn:n≤N):ENNReal.ofReal (a n)≤E*p n:=by
    apply (ENNReal.ofReal_le_ofReal (hcell R K 1 0 (bit s) n hn)).trans
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (terminal_boxes_le_endpoint hw hv hg hD hRK hBudget hn s r hr hroot hb) zero_le
  have hzero:p 0=Eq1906.zeroStep (stateRatio s) r (K+w^(-8:ℝ)) S:=by
    have hsr:0<stateRatio s:=valid_pos (stateRatio_valid s)
    simp [p,Eq1906Path.rawEndpointMass,Eq1906Path.pathIntegral,Eq1906.zeroStep,hr.le,hsr,div_self hr.ne']
  have hp : (∑ n∈range (N+1),p n)≤ENNReal.ofReal ((4*(N:ℝ)+1)*((K+w^(-8:ℝ))/r)^2*S) := by
    rw [sum_range_succ',hzero,add_comm]
    exact Eq1906Path.eq1906 (bit s) hs hr hS N
  have ha0 (n:ℕ):0≤a n:=sum_nonneg (fun d _=>by positivity)
  have hreal : 0≤Real.exp (101/w)*((4*(N:ℝ)+1)*((K+w^(-8:ℝ))/r)^2*S) :=by positivity
  apply (ENNReal.ofReal_le_ofReal_iff hreal).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun n _=>ha0 n),ENNReal.ofReal_mul (Real.exp_pos _).le]
  calc
    _ ≤ ∑ n∈range (N+1),E*p n := sum_le_sum (fun n hn=>hrow n (Nat.le_of_lt_succ (mem_range.mp hn)))
    _ = E*(∑ n∈range (N+1),p n) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hp zero_le

end
end DotJac20261227.Eq1911AllTerminal
