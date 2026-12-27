import DotJac20261227.Eq1916AllFields
import DotJac20261227.Eq1916PairGeometry
import DotJac20261227.Eq1916DiscreteHarmonic
import DotJac20261227.Eq1916WeightedUnion
import DotJac20261227.Eq1916CompactCuts
namespace DotJac20261227.Eq1916ActualCover
open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open FiniteHistoryTransport FinitePathMeasures TransitionKernels FinitePathGeometry
open HarmonicWeightKernel ArrivalKernelGeometry RegeneratingInverseBands
open Erdos970Dependency.MarkedVisits
open Eq1916PrefixTail Eq1916WeightedCut Eq1916TailTransfer Eq1916AllLinks Eq1916AllFields
open Eq1908OriginalGrid Eq1916OriginalLabels Eq1916OriginalPaths Eq1916DiscreteHarmonic
open Eq1916LabelFlow Eq1916WordRows Eq1916PathCells Eq1916PairGeometry
noncomputable section

def compactMiss (a j:ℕ) (r lo hi ell T:ℝ) : Set (Hist CostState j) :=
  closedNoHitEvent a j r lo hi ell ∩
  {h|stateRatio (last j h).1 ≤ T ∧
    ((199/100:ℝ) ≤ stateRatio (last j h).1 ∨ evenFlag (last j h).1=false)}

lemma compact_miss_meas (a j:ℕ) (r lo hi ell T:ℝ):MeasurableSet (compactMiss a j r lo hi ell T):=by
  apply (closedNoHitEvent_measurable _ _ _ _ _ _).inter
  exact (measurableSet_le ((stateRatio_measurable.comp measurable_fst).comp (last_measurable _)) measurable_const).inter
    ((measurableSet_le measurable_const ((stateRatio_measurable.comp measurable_fst).comp (last_measurable _))).union
      (measurableSet_eq_fun ((bit_meas.comp measurable_fst).comp (last_measurable _)) measurable_const))

def allMiss {w D:ℝ} (R Γ K lo hi v:ℝ) (e:Bool) (n:ℕ):Set (Hist CostState n):=
  ⋃u ∈ missedLabels w D R Γ K lo hi e n,cyl v u

lemma nohit_prefix {a j n:ℕ} (hj:j ≤ n) {v H:ℝ} {h:Hist CostState n}
    (hn:h ∉ anyPairHit a n v H) :
    histPrefix hj h ∉ anyPairHit a j v H := by
  rintro ⟨k,hk,hh⟩
  apply hn
  exact ⟨k,hk.trans hj,hh⟩

lemma prefix_last_coord {j n:ℕ} (hj:j ≤ n) (h:Hist CostState n):
    last j (histPrefix hj h)=atTotal h j:=by rw [atTotal_eq h hj];rfl

/-- Every actual continuous history cylinder from an original legal missed
label word crosses the second compact band. It has no genuine marked pair,
and its terminal endpoint lies in the claimed physical gap/ratio box.
This is an almost-everywhere containment, not a probability hypothesis. -/
theorem actual_cover {w D R K lo hi L H S T ell:ℝ} (hw:500 ≤ w) (hv:1 ≤ Real.log w)
    (hg:w^(-20:ℝ) ≤ w-D*Real.log w) (hD:1 ≤ D)
    (hlo:0<lo) (hhi:0<hi) (hT:0<T)
    (hL:0<L) (hH:0<H) (hBand:H<10*lo) (hEnd:K+w^(-8:ℝ)<L)
    (hBudget:K+w^(-8:ℝ) ≤ S*D)
    {n:ℕ} (hn:n ≤ ⌈100*Real.log w⌉₊)
    (hWide:2+(n:ℝ)/T<Real.log H-Real.log L)
    (s:State) (r:ℝ) (hr:0<r) (hroot:r=R+w^(-8:ℝ)) (hStart:H ≤ r)
    (a:ℕ) :
    let μ:=pathKernel harmonicKernel n (fun _=>(s,0))
    ∀ᵐ h ∂μ,
      h ∈ allMiss (w:=w) (D:=D) R (w^(-10:ℝ)) K lo hi (Real.log r) (bit s) n → ∃j:Fin (n+1),
          histPrefix (Nat.lt_succ_iff.mp j.isLt) h ∈ compactMiss a j.val r lo hi ell T ∧
          last n h ∈ terminal (Real.log r) (K+w^(-8:ℝ)) S := by
  dsimp only
  let v:=Real.log r
  let root:Hist CostState 0:=fun _=>(s,0)
  have hG0:gapValue v (last 0 root)=r:=by
    change Real.exp (Real.log r-0)=r; simp [Real.exp_log hr]
  filter_upwards [every_fields v root n,all_mass_flow v root n,
    any_hit_coordinate a n root hr hlo hhi] with h hf hflow hhit
  intro hh
  obtain ⟨u,hh'⟩:=mem_iUnion.mp hh
  obtain ⟨hu,hword⟩:=mem_iUnion.mp hh'
  let x:Fin n → ℝ:=fun i=>currentExponent v (atTotal h (i.val+1))
  let g:ℕ → ℝ:=fun i=>gapValue v (atTotal h i)
  let t:ℕ → ℝ:=fun i=>stateRatio (atTotal h (i+1)).1
  have hx (i:Fin n):x i ∈ Ioc (repr u i) (upper w D (u i)):=by
    have hm:=mem_word_at _ n h hword i.val i.isLt
    change currentExponent v (atIdx h (i.val+1) i.isLt) ∈ Ioc (pad (repr u) i.val) (pad (fun j=>upper w D (u j)) i.val) at hm
    rw [pad_coord,pad_coord] at hm
    simpa only [x,atTotal_eq h i.isLt] using hm
  have hrep (j:ℕ) (hj:j ≤ n):g j=radius (before n j) R (w^(-8:ℝ)) x:=by
    rw [show g j=gapValue v (atTotal h j) by rfl,(hf j hj).1,hG0,hroot,radius,sum_before hj]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hin: i<n:=(mem_range.mp hi).trans_le hj
    exact (pad_coord x ⟨i,hin⟩).symm
  have hbit (j:ℕ) (hj:j ≤ n):bit (atTotal h j).1=parityAt (bit s) j:=by
    rw [(hf j hj).2,parity_eq]; rfl
  have hxD (i:Fin n):D ≤ x i:=
    ((cells_fit (by linarith : 1<w) hg (u i)).1).trans (hx i).1.le
  obtain ⟨hodd,hend,hmiss⟩:=geometry hw hv hg hD hn hu x hx
  have htermGap:g n ≤ K+w^(-8:ℝ):=by rw [hrep n le_rfl];exact hend
  have hstartGap:g 0=r:=by
    change gapValue v (atTotal h 0)=r
    rw [(hf 0 (Nat.zero_le _)).1,hG0,Finset.range_zero,Finset.sum_empty,sub_zero]
  have hNo:h ∉ anyPairHit a n (Real.log (r/hi)) (Real.log (hi/(10*lo))) := by
    intro Hhit
    obtain ⟨i,z,hz,hzlo,hzhi,hxl,hxh⟩:=hhit Hhit
    have hb:parityAt (bit s) (i.val+1)=true:=by
      rw [←hbit _ i.isLt,atTotal_eq h i.isLt,hz]; rfl
    have ht:t i.val=z.1:=by
      change stateRatio (atTotal h (i.val+1)).1=z.1
      rw [atTotal_eq h i.isLt,hz]; rfl
    have hxe:x i=g (i.val+1)/t i.val:=rfl
    have htpos:0<t i.val:=valid_pos (stateRatio_valid _)
    have hgp:0<g (i.val+1):=Real.exp_pos _
    have hrat:radius (before n (i.val+1)) R (w^(-8:ℝ)) x/x i=t i.val:=by
      rw [←hrep _ i.isLt,hxe]; field_simp
    apply hmiss i hlo hb
    rw [hrat,ht]
    exact ⟨by simpa only [x,atTotal_eq h i.isLt] using hxl,
      by simpa only [x,atTotal_eq h i.isLt] using hxh,hzlo,hzhi⟩
  have hstep (j:ℕ) (hj:j<n):g (j+1)=g j*t j/(t j+1):=by
    let i:Fin n:=⟨j,hj⟩
    have hflow' :=hflow i
    have hx':g j=g (j+1)+g (j+1)/t j:=by
      change gapValue v (atTotal h j)=gapValue v (atTotal h (j+1))+gapValue v (atTotal h (j+1))/stateRatio (atTotal h (j+1)).1
      simp only [atTotal_eq h hj.le,atTotal_eq h hj]
      exact hflow'
    have hp:0<t j:=valid_pos (stateRatio_valid _)
    rw [hx']; field_simp
  have ht (j:ℕ) (_hj:j<n):(1:ℝ)/2 ≤ t j:=by
    have hv:=stateRatio_valid (atTotal h (j+1)).1
    cases he:(stateSide (atTotal h (j+1)).1) <;> rw [he] at hv <;> dsimp [Valid] at hv <;> dsimp [t] <;> linarith
  obtain ⟨j,hj,hgl,hgu,htj⟩:=Eq1916CompactCuts.physical_compact_crossing g t
    (fun _ _=>Real.exp_pos _) ht hstep hT hL hH (by rw [hstartGap];exact hStart)
    (htermGap.trans_lt hEnd) hWide
  let J:Fin (n+1):=⟨j+1,by omega⟩
  let p:=histPrefix (Nat.lt_succ_iff.mp J.isLt) h
  refine ⟨J,?_,?_⟩
  · refine ⟨⟨nohit_prefix _ hNo,Or.inl ?_⟩,?_,?_⟩
    · change gapAt r (last J.val p).2<10*lo
      rw [prefix_last_coord,←gapValue_log_eq_gapAt hr]
      exact hgu.trans_lt hBand
    · change stateRatio (last J.val p).1 ≤ T
      rw [prefix_last_coord]
      exact htj
    · change _ ≤ stateRatio (last J.val p).1 ∨ evenFlag (last J.val p).1=false
      rw [prefix_last_coord]
      by_cases hE:evenFlag (atTotal h (j+1)).1=false
      · exact Or.inr hE
      · left
        have hbe:bit (atTotal h (j+1)).1=true:=by
          change bit (atTotal h (j+1)).1 ≠ false at hE
          cases hB:bit (atTotal h (j+1)).1 <;> simp_all
        have hp:parityAt (bit s) j=false:=by
          rw [hbit (j+1) hj] at hbe
          rw [parity_eq] at hbe ⊢
          change Bool.not (bitAt (bit s) j)=true at hbe
          simpa using hbe
        let i:Fin n:=⟨j,hj⟩
        have h3:=hodd i hp
        rw [←hrep _ hj.le] at h3
        have hflow':g j=g (j+1)+x i:=by
          change gapValue v (atTotal h j)=gapValue v (atTotal h (j+1))+currentExponent v (atTotal h (j+1))
          simp only [atTotal_eq h hj.le,atTotal_eq h hj]
          exact hflow i
        have hxe:g (j+1)=x i*t j:=by
          change _=g (j+1)/t j*t j
          rw [div_mul_cancel₀ _ (valid_pos (stateRatio_valid _)).ne']
        have hxi:0<x i:=by linarith [hxD i]
        have ht2:2 ≤ t j:=by
          apply (le_of_mul_le_mul_right ?_ hxi)
          nlinarith only [h3,hflow',hxe]
        exact (by norm_num : (199/100:ℝ) ≤ 2).trans ht2
  · change gapValue v (last n h) ≤ K+w^(-8:ℝ) ∧ stateRatio (last n h).1 ≤ S
    rw [←atTotal_last h]
    refine ⟨htermGap,?_⟩
    by_cases hn':n=0
    · omega
    · have hj:n-1<n:=by omega
      let i:Fin n:=⟨n-1,hj⟩
      have hi:i.val+1=n:=by dsimp [i];omega
      have he:D ≤ currentExponent v (atTotal h n):=by
        simpa only [x,hi] using hxD i
      change D ≤ g n/stateRatio (atTotal h n).1 at he
      have hp:0<stateRatio (atTotal h n).1:=valid_pos (stateRatio_valid _)
      have hmul: D*stateRatio (atTotal h n).1 ≤ g n:=(le_div_iff₀ hp).mp he
      exact le_of_mul_le_mul_left (hmul.trans (htermGap.trans (by simpa only [mul_comm S D] using hBudget))) (by linarith : 0<D)
end
end DotJac20261227.Eq1916ActualCover






