import DotJac20261227.Eq1916OriginalUnion
import DotJac20261227.Eq1916ActualCover
import DotJac20261227.DayInnerMass1908

/-! Generic true harmonic rectangle bounds for the inner expansion in §172.3.
The lower mesh threshold can be log(w)^4; the upper cutoff and initial
applicable parity are not forced to be those of the outer tree. -/
namespace DotJac20261227.Eq1911InnerGrid
open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators Topology
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
open FiniteHistoryTransport FinitePathMeasures FinitePathGeometry TransitionKernels
open HarmonicWeightKernel ArrivalKernelGeometry RegeneratingInverseBands
open Eq1916WordRows Eq1916PathCells Eq1916DiscreteHarmonic Eq1916AllFields Eq1916AllLinks Eq1916TailTransfer
open Eq1916BinTransfer Eq1908SelectedCells
noncomputable section

/-- Concrete fieldwise legal full rectangle; no bound on its path mass is
assumed. All odd admission inequalities use the worst previous upper endpoints. -/
structure LegalBox {n:ℕ} (s:State) (r D K:ℝ) (a b : Fin n→ℝ) : Prop where
  lower : ∀ j,D≤a j
  interval : ∀ j,a j≤b j
  first : pad b 0≤currentExponent (Real.log r) (s,0)
  order : ∀ j, j+1<n → pad b (j+1)≤pad a j
  odd : ∀ j<n, bitAt (bit s) j=false → 3*pad b j≤r-∑ i∈range j,pad b i
  terminal : r-∑ i∈range n,pad a i≤K

def logBox {n:ℕ} (a b:Fin n→ℝ) : ℝ := ∏ i, (Real.log (b i)-Real.log (a i))
def genCyl {n:ℕ} (v:ℝ) (a b : Fin n→ℝ) : Set (Hist CostState n) := word (cells v (pad a) (pad b)) n

theorem logBox_nonneg {n:ℕ} {s:State} {r D K:ℝ} (hD:0<D) {a b:Fin n→ℝ} (h:LegalBox s r D K a b) : 0≤logBox a b := by
  unfold logBox
  apply prod_nonneg
  intro i _
  exact sub_nonneg.mpr (Real.log_le_log (hD.trans_le (h.lower i)) (h.interval i))

theorem legal_cylinder_mass {n:ℕ} {s:State} {r D K:ℝ} (hr:0<r) (hD:0<D) {a b:Fin n→ℝ} (h:LegalBox s r D K a b) :
    pathKernel harmonicKernel n (fun _=>(s,0)) (genCyl (Real.log r) a b)=ENNReal.ofReal (logBox a b) := by
  let root:Hist CostState 0:=fun _=>(s,0)
  have hg:gapValue (Real.log r) (last 0 root)=r:=by
    change Real.exp (Real.log r-0)=r; simp [Real.exp_log hr]
  unfold genCyl logBox
  rw [harmonic_word_mass]
  · rw [ENNReal.ofReal_prod_of_nonneg (fun j _=>sub_nonneg.mpr (Real.log_le_log (hD.trans_le (h.lower j)) (h.interval j))),
      ←Fin.prod_univ_eq_prod_range]
    apply Finset.prod_congr rfl
    intro i _
    rw [pad_coord,pad_coord]
  · intro j hj
    let i:Fin n:=⟨j,hj⟩
    change 0<pad a i.val ∧ pad a i.val≤pad b i.val
    rw [pad_coord,pad_coord]
    exact ⟨hD.trans_le (h.lower i),h.interval i⟩
  · exact h.first
  · exact h.order
  · intro j hj hodd
    rw [hg]
    exact h.odd j hj hodd

theorem legal_cylinder_terminal {n:ℕ} {s:State} {r D K S:ℝ} (hr:0<r) (hD:0<D) (hRK:K<r) (hBudget:K≤S*D)
    {a b:Fin n→ℝ} (hbox:LegalBox s r D K a b) :
    ∀ᵐ h ∂pathKernel harmonicKernel n (fun _=>(s,0)), h∈genCyl (Real.log r) a b →
      last n h∈terminal (Real.log r) K S := by
  let v:=Real.log r
  let root:Hist CostState 0:=fun _=>(s,0)
  have hg:gapValue v (last 0 root)=r:=by
    change Real.exp (Real.log r-0)=r; simp [Real.exp_log hr]
  filter_upwards [every_fields v root n] with h hf
  intro hh
  have hx (j:ℕ) (hj:j<n): pad a j < currentExponent v (atTotal h (j+1)) := by
    have hm:=mem_word_at _ n h hh j hj
    change currentExponent v (atIdx h (j+1) hj)∈Ioc (pad a j) (pad b j) at hm
    rw [atTotal_eq h hj]
    exact hm.1
  have he:gapValue v (atTotal h n)≤K := by
    have hl : (∑ j∈range n,pad a j)≤∑ j∈range n,currentExponent v (atTotal h (j+1)) :=
      sum_le_sum (fun j hj=>(hx j (mem_range.mp hj)).le)
    rw [(hf n le_rfl).1,hg]
    linarith [hbox.terminal]
  change gapValue v (last n h)≤K ∧ stateRatio (last n h).1≤S
  rw [←atTotal_last h]
  refine ⟨he,?_⟩
  by_cases hn:n=0
  · have ht:=hbox.terminal
    have hR:range n=∅:=by simp [hn]
    rw [hR,Finset.sum_empty,sub_zero] at ht
    linarith
  · have hj:n-1<n:=by omega
    let i:Fin n:=⟨n-1,hj⟩
    have hi:i.val+1=n:=by dsimp [i];omega
    have hxD:D≤currentExponent v (atTotal h n) := by
      have hj' := hx i.val i.isLt
      rw [pad_coord,hi] at hj'
      exact (hbox.lower i).trans hj'.le
    change D≤gapValue v (atTotal h n)/stateRatio (atTotal h n).1 at hxD
    have hp:0<stateRatio (atTotal h n).1 := valid_pos (stateRatio_valid _)
    have hm:= (le_div_iff₀ hp).mp hxD
    exact le_of_mul_le_mul_left (hm.trans (he.trans (by simpa only [mul_comm S D] using hBudget))) hD

/-- Finite union of disjoint geometric boxes for a fixed length. The
hypotheses are coordinate inequalities alone, not a mass or probability bound. -/
theorem legal_family_endpoint {ι:Type} [DecidableEq ι] {n:ℕ} (L:Finset ι) (a b:ι→Fin n→ℝ)
    (s:State) (r D K S:ℝ) (hr:0<r) (hD:0<D) (hRK:K<r) (hBudget:K≤S*D)
    (hb:∀u∈L,LegalBox s r D K (a u) (b u))
    (hsep:∀u∈L,∀u'∈L,u≠u'→∃ j,b u j≤a u' j ∨ b u' j≤a u j) :
    ENNReal.ofReal (∑ u∈L,logBox (a u) (b u)) ≤ Eq1906Path.rawEndpointMass n (bit s) r (stateRatio s) K S := by
  let v:=Real.log r
  let root:Hist CostState 0:=fun _=>(s,0)
  let A (u:ι):=cells v (pad (a u)) (pad (b u))
  let U:=⋃u∈L,genCyl v (a u) (b u)
  let C:=terminal v K S
  let μ:=pathKernel harmonicKernel n root
  have hG0:gapValue v (s,0)=r:=by change Real.exp (Real.log r-0)=r; simp [Real.exp_log hr]
  have hd (u:ι) (hu:u∈L) (u':ι) (hu':u'∈L) (hne:u≠u'):∃ i<n,Disjoint (A u i) (A u' i) := by
    obtain ⟨j,hj⟩:=hsep u hu u' hu' hne
    refine ⟨j.val,j.isLt,?_⟩
    apply Set.disjoint_left.mpr
    intro x hx hy
    change currentExponent v x∈Ioc (pad (a u) j.val) (pad (b u) j.val) at hx
    change currentExponent v x∈Ioc (pad (a u') j.val) (pad (b u') j.val) at hy
    rw [pad_coord,pad_coord] at hx hy
    rcases hj with hj|hj <;> linarith [hx.1,hx.2,hy.1,hy.2]
  have heq:μ U=ENNReal.ofReal (∑u∈L,logBox (a u) (b u)) := by
    change μ (⋃u∈L,word (A u) n)=_
    rw [disjoint_word_union μ L A (fun u _ i=>cells_meas _ _ _ _) hd,
      ENNReal.ofReal_sum_of_nonneg (fun u hu=>logBox_nonneg hD (hb u hu))]
    apply Finset.sum_congr rfl
    intro u hu
    exact legal_cylinder_mass hr hD (hb u hu)
  have hall:∀ᵐ h ∂μ,∀u:L,h∈genCyl v (a u.1) (b u.1) → last n h∈C := by
    simp only [ae_all_iff]
    intro u
    exact legal_cylinder_terminal hr hD hRK hBudget (hb u.1 u.2)
  rw [←heq]
  calc
    _ ≤ μ ((last n)⁻¹' C) := measure_mono_ae (by
      filter_upwards [hall] with h hh
      intro hu
      obtain ⟨u,hu'⟩:=mem_iUnion.mp hu
      obtain ⟨hL,hc⟩:=mem_iUnion.mp hu'
      exact hh ⟨u,hL⟩ hc)
    _ = (harmonicKernel^n) (s,0) C := by
      rw [←Measure.map_apply (last_measurable n) (terminal_meas _ _ _),pathMeasure_endpoint]
      rfl
    _ = _ := by rw [actual_endpoint_mass,hG0]; cases s <;> rfl

/-- Same fixed-length family all at once, with only the single summed real
endpoint estimate and no spurious additional N factor. -/
theorem legal_all_lengths {ι:ℕ→Type} [∀ n,DecidableEq (ι n)] (L:∀n,Finset (ι n)) (a b:∀n,ι n→Fin n→ℝ)
    (s:State) (r D K S:ℝ) (hr:0<r) (hD:0<D) (hRK:K<r) (hBudget:K≤S*D) (hS:1≤S)
    (hs:(199/100:ℝ)≤ stateRatio s ∨ bit s=false) (N:ℕ)
    (hb:∀n≤N,∀u∈L n,LegalBox s r D K (a n u) (b n u))
    (hsep:∀n≤N,∀u∈L n,∀u'∈L n,u≠u'→∃ j,b n u j≤a n u' j ∨ b n u' j≤a n u j) :
    (∑ n∈range (N+1),∑ u∈L n,logBox (a n u) (b n u))≤(4*(N:ℝ)+1)*(K/r)^2*S := by
  let p (n:ℕ):=Eq1906Path.rawEndpointMass n (bit s) r (stateRatio s) K S
  have hzero:p 0=Eq1906.zeroStep (stateRatio s) r K S:=by
    have hsr:0<stateRatio s:=valid_pos (stateRatio_valid s)
    simp [p,Eq1906Path.rawEndpointMass,Eq1906Path.pathIntegral,Eq1906.zeroStep,hr.le,hsr,div_self hr.ne']
  have hp:(∑ n∈range (N+1),p n)≤ENNReal.ofReal ((4*(N:ℝ)+1)*(K/r)^2*S) := by
    rw [sum_range_succ',hzero,add_comm]
    exact Eq1906Path.eq1906 (bit s) hs hr hS N
  have hs0:0≤S:=by linarith
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤(4*(N:ℝ)+1)*(K/r)^2*S)).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun n hn=>sum_nonneg (fun u hu=>logBox_nonneg hD (hb n (Nat.le_of_lt_succ (mem_range.mp hn)) u hu))) ]
  exact (sum_le_sum (fun n hn=>legal_family_endpoint (L n) (a n) (b n) s r D K S hr hD hRK hBudget
    (hb n (Nat.le_of_lt_succ (mem_range.mp hn))) (hsep n (Nat.le_of_lt_succ (mem_range.mp hn))))).trans hp

/-- Actual product envelope over arbitrary disjoint label rectangles, with
the true inner-cell PNT theorem used at x≥v^4 and actual harmonic path mass. -/
def products {ι:Type} [DecidableEq ι] {n:ℕ} (w:ℝ) (L:Finset ι) (a b:ι→Fin n→ℝ) : Finset ℕ :=
  (L.biUnion (fun u=>atoms (fun j=>actualBin w (a u j) (b u j)))).image (fun f=>∏ i,f i)

theorem actual_inner_product_sum : ∀ᶠ w:ℝ in atTop,
    ∀ (s:State) (r D K S:ℝ), 0<r → 0<D → K<r → K≤S*D → 1≤S →
      ((199/100:ℝ)≤ stateRatio s ∨ bit s=false) →
    ∀ {ι:ℕ→Type} [∀ n,DecidableEq (ι n)] (L:∀n,Finset (ι n)) (a b:∀n,ι n→Fin n→ℝ),
      let N:=⌈100*Real.log w⌉₊;
      (∀ n≤N,∀ u∈L n, LegalBox s r D K (a n u) (b n u)) →
      (∀ n≤N,∀u∈L n,∀i,(Real.log w)^4≤a n u i ∧ a n u i≤b n u i ∧
        w^(-20:ℝ)/2 ≤ (b n u i-a n u i)*Real.log w ∧ b n u i*Real.log w ≤ w) →
      (∀n≤N,∀u∈L n,∀u'∈L n,u≠u'→∃j,b n u j≤a n u' j ∨ b n u' j≤a n u j) →
      (∑ n∈range (N+1),∑ d∈products w (L n) (a n) (b n),1/(d:ℝ)) ≤
      Real.exp (101/w)*((4*(N:ℝ)+1)*(K/r)^2*S) := by
  filter_upwards [DayInnerMass1908.inner_actual_boxes_relative (A:=2) (by norm_num),eventually_ge_atTop (2:ℝ)] with w hcell hw
  intro s r D K S hr hD hRK hBudget hS hs ι inst L a b
  dsimp only
  intro hb hg hsep
  let N:=⌈100*Real.log w⌉₊
  have hrow (n:ℕ) (hn:n≤N): (∑ d∈products w (L n) (a n) (b n),1/(d:ℝ)) ≤
      Real.exp (101/w)*(∑u∈L n,logBox (a n u) (b n u)) := by
    calc
      _ ≤ ∑ f∈(L n).biUnion (fun u=>atoms (fun i=>actualBin w (a n u i) (b n u i))),1/((∏i,f i:ℕ):ℝ) := by
        unfold products
        apply Finset.sum_image_le_of_nonneg
        intro _ _; positivity
      _ ≤ (1+w^(-2:ℝ))^n*(∑u∈L n,logBox (a n u) (b n u)) := hcell n (L n) (a n) (b n) (hg n hn) (hsep n hn)
      _ ≤ _ := mul_le_mul_of_nonneg_right (original_horizon_factor hw hn) (sum_nonneg (fun u hu=>logBox_nonneg hD (hb n hn u hu)))
  calc
    _ ≤ ∑ n∈range (N+1),Real.exp (101/w)*(∑u∈L n,logBox (a n u) (b n u)) := sum_le_sum (fun n hn=>hrow n (Nat.le_of_lt_succ (mem_range.mp hn)))
    _ = Real.exp (101/w)*(∑ n∈range (N+1),∑ u∈L n,logBox (a n u) (b n u)) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (legal_all_lengths L a b s r D K S hr hD hRK hBudget hS hs N hb hsep) (Real.exp_pos _).le

end
end DotJac20261227.Eq1911InnerGrid
