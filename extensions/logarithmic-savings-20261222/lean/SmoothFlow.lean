import FlowContraction
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp

/-! §158.1: eliminate the moving jump in the *exact* odd branch by moving
the upper endpoint of its integral; this gives a jointly continuous global
extension of the actual Volterra map. -/
open Real Set MeasureTheory
namespace JacobsthalQueue.Flow
noncomputable section
def PairCont (F : Pair) := ∀ i, Continuous (fun p : ℝ × ℝ => F i p.1 p.2)
def capped (r b : ℝ) := max 1 (min b (r/3))
def kernel (F : Pair) (i : Bool) (r x : ℝ) := (if i then
  max (F false (r-x+1) x) 0 else F true (r-x+1) x) / max 1 x
def smooth (F : Pair) (i : Bool) (r b : ℝ) := 1 -
  ∫ x in 1..(if i then capped r b else max 1 b), kernel F i r x

theorem kernel_cont {F : Pair} (hf : PairCont F) (i : Bool) :
    Continuous (fun p : ℝ × ℝ => kernel F i p.1 p.2) := by
  have aux (j : Bool) : Continuous (fun p : ℝ × ℝ => F j (p.1-p.2+1) p.2) :=
    (hf j).comp (show Continuous (fun p : ℝ × ℝ => (p.1-p.2+1,p.2)) by fun_prop)
  have hn (p : ℝ × ℝ) : max 1 p.2 ≠ 0 := ne_of_gt (zero_lt_one.trans_le (le_max_left ..))
  cases i <;> simp only [kernel,Bool.false_eq_true,ite_false,ite_true]
  · exact (aux true).div (continuous_const.max continuous_snd) hn
  · exact ((aux false).max continuous_const).div (continuous_const.max continuous_snd) hn

theorem smooth_cont {F : Pair} (hf : PairCont F) : PairCont (smooth F) := by
  intro i
  have hk : Continuous (Function.uncurry (fun (p : ℝ × ℝ) x => kernel F i p.1 x)) :=
    (kernel_cont hf i).comp
      (show Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.2)) by fun_prop)
  have he : Continuous (fun p : ℝ × ℝ => if i then capped p.1 p.2 else max 1 p.2) := by
    cases i <;> simp only [capped,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  apply continuous_const.sub
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hk he

theorem threshold_cut (f : ℝ → ℝ) {r b : ℝ} (hb : 1≤b) :
    (∫ x in 1..b, (Iic (r/3)).indicator f x) = ∫ x in 1..capped r b,f x := by
  have he : Ioc 1 b ∩ Iic (r/3) = Ioc 1 (capped r b) := by
    ext x; simp only [mem_inter_iff,mem_Ioc,mem_Iic,capped]
    by_cases h : 1 < x
    · simp only [h,true_and,le_max_iff,le_min_iff,not_le.mpr h,false_or]
    · simp [h]
  rw [intervalIntegral.integral_of_le hb,intervalIntegral.integral_of_le (show 1 ≤ capped r b from le_max_left ..),
    MeasureTheory.setIntegral_indicator measurableSet_Iic,he]

theorem extend_step {F : Pair} {r b : ℝ} (hb : 1≤b) (i : Bool) :
    smooth F i r b = step F i r b := by
  cases i
  · change 1 - (∫ x in 1..max 1 b,kernel F false r x) = 1 - _
    congr 1
    rw [max_eq_right hb]
    apply intervalIntegral.integral_congr; intro x hx
    rw [uIcc_of_le hb] at hx
    simp [kernel,edge,max_eq_right hx.1]
  · change 1 - (∫ x in 1..capped r b,kernel F true r x) = 1 - _
    rw [← threshold_cut _ hb]
    congr 1
    apply intervalIntegral.integral_congr; intro x hx
    rw [uIcc_of_le hb] at hx
    by_cases h : 3*x≤r
    · have hx' : x∈Iic (r/3) := by change x≤r/3; linarith
      simp [indicator_of_mem hx',kernel,edge,h,max_eq_right hx.1]
    · have hx' : x∉Iic (r/3) := by change ¬ x≤r/3; linarith
      simp [indicator_of_notMem hx',edge,h]

theorem continuous_section {F : Pair} (hf : PairCont F) (D : ℝ) : SectionOK D F := by
  intro i r b hb
  have hk : Continuous (fun x : ℝ => kernel F i r x) :=
    (kernel_cont hf i).comp (continuous_const.prodMk continuous_id)
  have base := hk.intervalIntegrable (μ:=volume) 1 b
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1] at base ⊢
  cases i
  · apply base.congr_fun _ measurableSet_Ioc
    intro x hx; simp [edge,kernel,max_eq_right hx.1.le]
  · have hki := base.indicator (measurableSet_Iic (a:=r/3))
    apply hki.congr_fun _ measurableSet_Ioc
    intro x hx
    by_cases h : 3*x≤r
    · have hh : x∈Iic (r/3) := by change x≤r/3; linarith
      simp [hh,kernel,edge,h,max_eq_right hx.1.le]
    · have hh : x∉Iic (r/3) := by change ¬x≤r/3; linarith
      simp [hh,edge,h]
end
end JacobsthalQueue.Flow
