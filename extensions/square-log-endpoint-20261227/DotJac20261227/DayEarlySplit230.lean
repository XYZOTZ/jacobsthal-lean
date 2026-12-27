import DotJac20261227.DayEarlyTruncScalar230

open Finset Real
open scoped BigOperators
namespace DotJac20261227.DayEarlySplit230
noncomputable section

def clip (lo hi x : ℝ) := max 0 (min (hi-lo) (x-lo))

theorem telescoping (n : ℕ) (L : ℕ → ℝ) :
    (∑ j ∈ range n, (L j-L (j+1))) = L 0-L n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sum_range_succ, ih]
      ring

/-- Clipped-log argument for the source band crossing in §173.2.
A legal path starting above 2εv, ending below εv and taking at most
9v steps must contain a step whose *new* log radius is inside the
band, with logarithmic drop at least ε/20.  The shift by 1 makes
boundary crossings harmless because legal drops are at most .71. -/
theorem band_drop (n : ℕ) (v ε : ℝ) (L : ℕ → ℝ)
    (_hv : 0 < v) (hε : 0 < ε) (hscale : 2 ≤ ε*v)
    (hn : (n:ℝ) ≤ 9*v)
    (hstart : 2*ε*v ≤ L 0) (hend : L n ≤ ε*v)
    (hstep : ∀ j < n, 0 ≤ L j-L (j+1) ∧ L j-L (j+1) ≤ 71/100) :
    ∃ j < n, ε*v ≤ L (j+1) ∧ L (j+1) ≤ 2*ε*v ∧
      ε/20 ≤ L j-L (j+1) := by
  let lo := ε*v+1
  let hi := 2*ε*v
  let C := fun j => clip lo hi (L j)
  have hlohi : lo ≤ hi := by dsimp [lo,hi]; nlinarith
  have hC0 : C 0 = hi-lo := by
    dsimp [C,clip]
    rw [min_eq_left (sub_le_sub_right (by exact hstart) lo)]
    exact max_eq_right (sub_nonneg.mpr hlohi)
  have hCn : C n = 0 := by
    have hnlo : L n-lo ≤ 0 := by dsimp [lo]; linarith
    dsimp [C,clip]
    exact max_eq_left ((min_le_right _ _).trans hnlo)
  by_contra! hbad
  have hc : ∀ j < n, C j-C (j+1) ≤ ε/20 := by
    intro j hj
    rcases hstep j hj with ⟨hdec,hupper⟩
    by_cases hlow : ε*v ≤ L (j+1)
    · by_cases hhigh : L (j+1) ≤ 2*ε*v
      · have hsm : L j-L (j+1) < ε/20 := hbad j hj hlow hhigh
        have hL : L j ≤ L (j+1)+ε/20 := by linarith
        have hd : 0 ≤ ε/20 := by positivity
        -- clip is 1-Lipschitz by two pointwise min/max inequalities.
        have hm :
            min (hi-lo) (L j-lo) ≤ min (hi-lo) (L (j+1)-lo)+ε/20 := by
          by_cases h : hi-lo ≤ L (j+1)-lo
          · rw [min_eq_left h]
            linarith [min_le_left (hi-lo) (L j-lo)]
          · rw [min_eq_right (le_of_not_ge h)]
            linarith [min_le_right (hi-lo) (L j-lo)]
        have hmax :
            max 0 (min (hi-lo) (L j-lo)) ≤
              max 0 (min (hi-lo) (L (j+1)-lo))+ε/20 := by
          apply max_le
          · linarith [le_max_left (0:ℝ) (min (hi-lo) (L (j+1)-lo))]
          · linarith [le_max_right (0:ℝ) (min (hi-lo) (L (j+1)-lo))]
        dsimp [C,clip]
        linarith
      · have hjhi : hi ≤ L j := by dsimp [hi]; linarith
        have hj1hi : hi ≤ L (j+1) := by dsimp [hi]; linarith
        dsimp [C,clip]
        rw [min_eq_left (sub_le_sub_right hjhi lo),
          min_eq_left (sub_le_sub_right hj1hi lo)]
        rw [sub_self]
        positivity
    · have hjlo : L j-lo ≤ 0 := by dsimp [lo]; linarith
      have hj1lo : L (j+1)-lo ≤ 0 := by dsimp [lo]; linarith
      dsimp [C,clip]
      rw [max_eq_left ((min_le_right _ _).trans hjlo),
        max_eq_left ((min_le_right _ _).trans hj1lo)]
      rw [sub_self]
      positivity
  have hsum :
      (∑ j ∈ range n,(C j-C (j+1))) ≤ (n:ℝ)*(ε/20) := by
    calc
      _ ≤ ∑ _j ∈ range n, ε/20 := sum_le_sum fun j hj => hc j (mem_range.mp hj)
      _ = _ := by simp
  rw [telescoping n C,hC0,hCn] at hsum
  dsimp [lo,hi] at hsum
  nlinarith only [hsum,mul_le_mul_of_nonneg_right hn (show 0 ≤ ε/20 by positivity),hscale]

/-- For legal source ratio S > 0, a logarithmic drop ≥ ε/20 forces
S ≤ 20/ε. Thus the band-drop step is a valid bounded-ratio split. -/
theorem bounded_ratio {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (h : ε/20 ≤ log (1+1/s)) : s ≤ 20/ε := by
  have hx : 0 < 1+1/s := by positivity
  have hlog : log (1+1/s) ≤ 1/s := by
    linarith only [Real.log_le_sub_one_of_pos hx]
  apply (le_div_iff₀ hε).mpr
  have hh : (ε/20)*s ≤ 1 := by
    exact (le_div_iff₀ hs).mp (h.trans hlog)
  nlinarith

#print axioms telescoping
#print axioms band_drop
#print axioms bounded_ratio
end
end DotJac20261227.DayEarlySplit230
