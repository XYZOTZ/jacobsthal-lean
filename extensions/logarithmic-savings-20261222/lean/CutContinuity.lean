import LocalLeibniz
open Real Set MeasureTheory Filter Topology
namespace JacobsthalQueue.Fixed
open Flow
noncomputable section

theorem cut_even_eq (Q : Pair) (L : ℝ→ℝ) (r : ℝ) {b : ℝ} (hb : 0<b) :
    cutE Q L r b = (r*max (r-2*b) 0/b)*(Q false r b-L (r/b)/b) := by
  by_cases h : 2*b<r
  · simp only [cutE,h,ite_true,max_eq_left (sub_nonneg.mpr h.le),weightE]
    field_simp [hb.ne'] <;> ring
  · simp [cutE,h,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]

theorem cut_odd_eq (Q : Pair) (U : ℝ→ℝ) (r : ℝ) {b : ℝ} (hb : 0<b) :
    cutO Q U r b = ((max (r-b) 0)^2/b)*(U (r/b)/b-Q true r b) := by
  by_cases h : b<r
  · simp only [cutO,h,ite_true,max_eq_left (sub_nonneg.mpr h.le),weightO]
    field_simp [hb.ne'] <;> ring
  · simp [cutO,h,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]

def quadrant : Set (ℝ×ℝ) := {p | 0<p.1 ∧ 0<p.2}

theorem cut_joint_cont {Q : Pair} (hf : PairCont Q) (L U : ℝ→ℝ)
    (hl : ContinuousOn L (Ioi 0)) (hu : ContinuousOn U (Ioi 0)) :
    ContinuousOn (fun p:ℝ×ℝ => cutE Q L p.1 p.2) quadrant ∧
    ContinuousOn (fun p:ℝ×ℝ => cutO Q U p.1 p.2) quadrant := by
  have hb' : ∀ p∈quadrant, p.2≠0 := fun _ hp => hp.2.ne'
  have hquot : ContinuousOn (fun p:ℝ×ℝ => p.1/p.2) quadrant :=
    continuous_fst.continuousOn.div continuous_snd.continuousOn hb'
  have hmap : MapsTo (fun p:ℝ×ℝ => p.1/p.2) quadrant (Ioi 0) :=
    fun _ hp => div_pos hp.1 hp.2
  constructor
  · apply ContinuousOn.congr (f:=fun p:ℝ×ℝ =>
        (p.1*max (p.1-2*p.2) 0/p.2)*(Q false p.1 p.2-L (p.1/p.2)/p.2))
    · apply ContinuousOn.mul
      · apply ContinuousOn.div _ continuous_snd.continuousOn hb'
        fun_prop
      · exact (hf false).continuousOn.sub ((hl.comp hquot hmap).div continuous_snd.continuousOn hb')
    · exact fun p hp => cut_even_eq Q L p.1 hp.2
  · apply ContinuousOn.congr (f:=fun p:ℝ×ℝ =>
        (max (p.1-p.2) 0)^2/p.2*(U (p.1/p.2)/p.2-Q true p.1 p.2))
    · apply ContinuousOn.mul
      · apply ContinuousOn.div _ continuous_snd.continuousOn hb'
        fun_prop
      · exact ((hu.comp hquot hmap).div continuous_snd.continuousOn hb').sub (hf true).continuousOn
    · exact fun p hp => cut_odd_eq Q U p.1 hp.2
end
end JacobsthalQueue.Fixed