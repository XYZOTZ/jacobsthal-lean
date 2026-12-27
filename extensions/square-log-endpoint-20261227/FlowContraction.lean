import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Separate new observation on §158.1: in a b²-weighted sup norm the
nonlinear Volterra step contracts by 1/2, uniformly in D. This validates
uniqueness for bounded integrable solutions without estimating factorials. -/
open Real Set MeasureTheory Filter
open scoped Topology
namespace JacobsthalQueue.Flow
noncomputable section

abbrev Pair := Bool → ℝ → ℝ → ℝ
/-- false = e, true = o. The threshold and positive part are retained. -/
def edge (F : Pair) (i : Bool) (r x : ℝ) := if i then
    if 3*x ≤ r then max (F false (r-x+1) x) 0 else 0
  else F true (r-x+1) x

def step (F : Pair) (i : Bool) (r b : ℝ) := 1 - ∫ x in 1..b, edge F i r x/x

def SectionOK (D : ℝ) (F : Pair) := ∀ i r b, b ∈ Icc 1 D →
  IntervalIntegrable (fun x => edge F i r x/x) volume 1 b

theorem edge_lipschitz (F G : Pair) {x M : ℝ} (hM : 0≤M)
    (h : ∀ i r, |F i r x-G i r x| ≤ M) (i : Bool) (r : ℝ) :
    |edge F i r x-edge G i r x| ≤ M := by
  cases i
  · exact h _ _
  · by_cases hx : 3*x≤r
    · simp only [edge,ite_true,hx]
      exact (abs_max_sub_max_le_abs _ _ _).trans (h _ _)
    · simpa [edge,hx] using hM

theorem contraction (F G : Pair) {D M : ℝ} (hM : 0≤M)
    (hf : SectionOK D F) (hg : SectionOK D G)
    (h : ∀ i r x, x∈Icc 1 D → |F i r x-G i r x| ≤ M*x^2)
    (i : Bool) (r b : ℝ) (hb : b∈Icc 1 D) :
    |step F i r b-step G i r b| ≤ (M/2)*b^2 := by
  let f x := edge F i r x/x
  let g x := edge G i r x/x
  let w x := M*x
  have hfg : ∀ x ∈ Icc 1 b, |f x-g x| ≤ w x := by
    intro x hx
    have hp : 0<x := zero_lt_one.trans_le hx.1
    have he := edge_lipschitz F G (M := M*x^2) (by positivity)
      (fun i r => h i r x ⟨hx.1,hx.2.trans hb.2⟩) i r
    dsimp only [f,g,w]
    rw [← sub_div,abs_div, abs_of_pos hp]
    apply (div_le_iff₀ hp).mpr
    nlinarith only [he]
  have iw : IntervalIntegrable w volume 1 b :=
    (continuous_const.mul continuous_id).intervalIntegrable 1 b
  have ifg := (hf i r b hb).sub (hg i r b hb)
  have igf := (hg i r b hb).sub (hf i r b hb)
  have boundW : (∫ x in 1..b, w x) ≤ (M/2)*b^2 := by
    dsimp only [w]
    rw [intervalIntegral.integral_const_mul,integral_id]
    nlinarith only [hM]
  have hA := (intervalIntegral.integral_mono_on hb.1 ifg iw
    (fun x hx => (le_abs_self (f x-g x)).trans (hfg x hx))).trans boundW
  have hB := (intervalIntegral.integral_mono_on hb.1 igf iw
    (fun x hx => (le_abs_self (g x-f x)).trans ((abs_sub_comm _ _).le.trans (hfg x hx)))).trans boundW
  rw [intervalIntegral.integral_sub (hf i r b hb) (hg i r b hb)] at hA
  rw [intervalIntegral.integral_sub (hg i r b hb) (hf i r b hb)] at hB
  apply abs_le.mpr
  unfold step
  constructor <;> linarith

/-- Restricted uniqueness for exactly the two integral equations (1751).
Integrability and bounded weighted distance of the solutions are explicit;
existence, smoothness, and lower sieve estimates are different results. -/
theorem unique (F G : Pair) {D M : ℝ} (hM : 0≤M) (hf : SectionOK D F)
    (hg : SectionOK D G)
    (ff : ∀ i r b, b∈Icc 1 D → F i r b=step F i r b)
    (gg : ∀ i r b, b∈Icc 1 D → G i r b=step G i r b)
    (bounded : ∀ i r x, x∈Icc 1 D → |F i r x-G i r x|≤M*x^2)
    (i : Bool) (r b : ℝ) (hb : b∈Icc 1 D) : F i r b=G i r b := by
  have hh (n : ℕ) : ∀ j u t, t∈Icc 1 D →
      |F j u t-G j u t| ≤ (M*(1/2:ℝ)^n)*t^2 := by
    induction n with
    | zero => simpa using bounded
    | succ n ih =>
      intro j u t ht
      have hc := contraction F G (M := M*(1/2:ℝ)^n) (by positivity) hf hg ih j u t ht
      rw [ff j u t ht,gg j u t ht]
      convert hc using 1; rw [pow_succ]; ring
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)<1)).const_mul M).mul_const (b^2)
  rw [mul_zero,zero_mul] at lim
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (ge_of_tendsto lim (Eventually.of_forall fun n => hh n i r b hb)) (abs_nonneg _)))

end
end JacobsthalQueue.Flow