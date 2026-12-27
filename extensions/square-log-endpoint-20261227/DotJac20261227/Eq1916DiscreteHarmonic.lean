import DotJac20261227.Eq1916OriginalPaths
import DotJac20261227.Eq1916WordRows
namespace DotJac20261227.Eq1916DiscreteHarmonic
open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal ProbabilityTheory BigOperators
open OAI.Erdos970.NumberTheoryLean
open FiniteHistoryTransport FinitePathMeasures FinitePathGeometry TransitionKernels
open HarmonicWeightKernel ArrivalKernelGeometry RegeneratingInverseBands
open Eq1908OriginalGrid Eq1916OriginalLabels Eq1916LabelFlow Eq1916WordRows Eq1916PathCells
noncomputable section

def pad {n:ℕ} (f:Fin n → ℝ) (i:ℕ) : ℝ := if h:i<n then f ⟨i,h⟩ else 0
lemma pad_coord {n:ℕ} (f:Fin n → ℝ) (i:Fin n) : pad f i.val=f i := by simp [pad,i.isLt]
lemma sum_before {n k:ℕ} (hk:k ≤ n) (f:Fin n → ℝ) :
    ∑i ∈ before n k,f i=∑j ∈ range k,pad f j := by
  apply Finset.sum_bij (fun i _ => i.val)
  · intro i hi; exact mem_range.mpr (mem_filter.mp hi).2
  · intro a _ b _ he; exact Fin.ext he
  · intro j hj
    have hjk:=mem_range.mp hj
    exact ⟨⟨j,hjk.trans_le hk⟩,mem_filter.mpr ⟨mem_univ _,hjk⟩,rfl⟩
  · intro i _;exact (pad_coord f i).symm

lemma parity_eq (e:Bool) (j:ℕ) : parityAt e j=bitAt e j:=by
  induction j with
  | zero => simp [parityAt,bitAt]
  | succ j ih =>
    rw [bitAt,←ih]
    cases e <;> by_cases h:Even j <;> simp [parityAt,Nat.even_add_one,h]

def cyl {w D:ℝ} {n:ℕ} (v:ℝ) (u:Word w D n) : Set (Hist CostState n) :=
  word (cells v (pad (repr u)) (pad (fun i=>upper w D (u i)))) n

theorem original_cylinder {w D R K lo hi:ℝ} (hw:500 ≤ w) (hv:1 ≤ Real.log w)
    (hg:w^(-20:ℝ) ≤ w-D*Real.log w) (hD:1 ≤ D)
    {n:ℕ} (hn:n ≤ ⌈100*Real.log w⌉₊) {e:Bool} {u:Word w D n}
    (hu:u ∈ missedLabels w D R (w^(-10:ℝ)) K lo hi e n)
    (v:ℝ) (root:Hist CostState 0) (hr:gapValue v (last 0 root)=R+w^(-8:ℝ))
    (hb:w/Real.log w ≤ currentExponent v (last 0 root)) (he:bit (last 0 root).1=e) :
    pathKernel harmonicKernel n root (cyl v u) =
      ∏i:Fin n,ENNReal.ofReal (Real.log (upper w D (u i))-Real.log (repr u i)) := by
  let t:Fin n → ℝ:=fun i=>upper w D (u i)
  have hw':1<w:=by linarith
  have hs (i:Fin n):=cells_fit hw' hg (u i)
  have hξ:=Real.rpow_pos_of_pos (zero_lt_one.trans hw') (-20:ℝ)
  have hl (i:Fin n) : repr u i<t i := by
    have hprod:=lt_of_lt_of_le (show 0<w^(-20:ℝ)/2 by positivity) (hs i).2.2.1
    have hp:=pos_of_mul_pos_left hprod (show 0 ≤ Real.log w by linarith)
    exact sub_pos.mp hp
  have hmem:∀i:Fin n,t i ∈ Ioc (repr u i) (upper w D (u i)):=fun i=>⟨hl i,le_rfl⟩
  have hgeom:=(Eq1916OriginalPaths.geometry hw hv hg hD hn hu t hmem).1
  have hdecr:StrictAnti u:=(mem_filter.mp hu).2.1
  have hvol:=harmonic_word_mass v (pad (repr u)) (pad t) root n
  rw [show cyl v u=word (cells v (pad (repr u)) (pad t)) n by rfl]
  rw [hvol]
  · exact (Fin.prod_univ_eq_prod_range (fun j =>
      ENNReal.ofReal (Real.log (pad t j)-Real.log (pad (repr u) j))) n).symm.trans
        (Finset.prod_congr rfl (fun i _ => by rw [pad_coord,pad_coord]))
  · intro i hi
    let j:Fin n:=⟨i,hi⟩
    change 0<pad (repr u) j.val ∧ pad (repr u) j.val ≤ pad t j.val
    rw [pad_coord,pad_coord]
    exact ⟨(by linarith [(hs j).1] : 0<lower w D (u j)),(hl j).le⟩
  · by_cases h:0<n
    · let i:Fin n:=⟨0,h⟩
      change pad t i.val ≤ _
      rw [pad_coord]
      exact ((le_div_iff₀ (by linarith : 0<Real.log w)).mpr (hs i).2.2.2.2).trans hb
    · simp [pad,h,(currentExponent_pos v _).le]
  · intro i hi
    let j:Fin n:=⟨i,by omega⟩
    let k:Fin n:=⟨i+1,hi⟩
    change pad t k.val ≤ pad (repr u) j.val
    rw [pad_coord,pad_coord]
    exact separated hw' hg (hdecr (by exact i.lt_succ_self : j<k))
  · intro i hi hp
    let j:Fin n:=⟨i,hi⟩
    have hodd:parityAt e j.val=false:=by rw [parity_eq,←he];exact hp
    have h:=hgeom j hodd
    change 3*t j ≤ R+w^(-8:ℝ)-∑k ∈ before n j.val,t k at h
    rw [sum_before hi.le] at h
    change 3*pad t j.val ≤ _
    rw [pad_coord,hr];exact h

end
end DotJac20261227.Eq1916DiscreteHarmonic


