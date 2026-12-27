import Mathlib

namespace DotJac20261227.StopCommonInterval177
noncomputable section

/-- Exact original (1966) common m interval over the entire real p segment
[x,x+h]. Both endpoints handle either sign of A without swapping bounds. -/
def lowerAt (Q A q x : ℝ) := (Q-A)/(x*q)
def upperAt (Q Y A q x : ℝ) := (Q*Y-A)/(x*q)
def lowerCommon (Q A q x h : ℝ) := max (lowerAt Q A q x) (lowerAt Q A q (x+h))
def upperCommon (Q Y A q x h : ℝ) := min (upperAt Q Y A q x) (upperAt Q Y A q (x+h))

theorem ratio_in_endpoint_range {u q x h p : ℝ} (hq : 0< q) (hx : 0< x)
    (hh : 0≤ h) (hp : x≤ p) (hp' : p≤ x+h) :
    min (u/(x*q)) (u/((x+h)*q)) ≤ u/(p*q) ∧
      u/(p*q)≤ max (u/(x*q)) (u/((x+h)*q)) := by
  have hp0 : 0< p := hx.trans_le hp
  have hx' : 0< x+h := by linarith
  have hleft : x*q≤ p*q := mul_le_mul_of_nonneg_right hp hq.le
  have hright : p*q≤ (x+h)*q := mul_le_mul_of_nonneg_right hp' hq.le
  by_cases hu : 0≤ u
  · have h1 := div_le_div_of_nonneg_left hu (mul_pos hx hq) hleft
    have h2 := div_le_div_of_nonneg_left hu (mul_pos hp0 hq) hright
    exact ⟨(min_le_right _ _).trans h2,h1.trans (le_max_left _ _)⟩
  · have hu' : 0≤ -u := by linarith
    have h1 := div_le_div_of_nonneg_left hu' (mul_pos hx hq) hleft
    have h2 := div_le_div_of_nonneg_left hu' (mul_pos hp0 hq) hright
    rw [neg_div,neg_div] at h1 h2
    exact ⟨(min_le_left _ _).trans (by linarith), (show u/(p*q)≤ u/((x+h)*q) by linarith).trans (le_max_right _ _)⟩

/-- Actual common interval implies original integer bands simultaneously
for ALL real p in the subsegment. -/
theorem common_band {Q Y A q x h m p : ℝ} (hq : 0< q) (hx : 0< x) (hh : 0≤ h)
    (hp : x≤ p) (hp' : p≤ x+h)
    (hm : lowerCommon Q A q x h≤ m) (hm' : m≤ upperCommon Q Y A q x h) :
    Q≤ A+p*q*m ∧ A+p*q*m≤ Q*Y := by
  have hp0 : 0< p := hx.trans_le hp
  have hl := (ratio_in_endpoint_range (u:=Q-A) hq hx hh hp hp').2
  have hu := (ratio_in_endpoint_range (u:=Q*Y-A) hq hx hh hp hp').1
  have hlow : (Q-A)/(p*q)≤ m := hl.trans hm
  have hhigh : m≤ (Q*Y-A)/(p*q) := hm'.trans hu
  have h1 := (div_le_iff₀ (mul_pos hp0 hq)).mp hlow
  have h2 := (le_div_iff₀ (mul_pos hp0 hq)).mp hhigh
  constructor <;> linarith only [h1,h2,show m*(p*q)=p*q*m by ring]

/-- Precise difference between the two endpoint values, including sign. -/
theorem ratio_endpoint_difference (u : ℝ) {q x h : ℝ} (hq : 0< q) (hx : 0< x) (hh : 0≤ h) :
    |u/(x*q)-u/((x+h)*q)|=|u/(x*q)| * (h/(x+h)) := by
  have hx' : 0< x+h := by linarith
  have he : u/(x*q)-u/((x+h)*q)=u/(x*q)*(h/(x+h)) := by
    field_simp [hq.ne',hx.ne',hx'.ne']
    ring
  rw [he,abs_mul,abs_of_nonneg (div_nonneg hh hx'.le)]

/-- Actual common interval length lower, with explicit endpoint change
and the source Q/(xq) correction for n≥1. -/
theorem common_length_lower {Q Y A q x h : ℝ} (hq : 0< q) (hx : 0< x) (hh : 0≤ h) :
    Q*(Y/(x*q))-Q/(x*q)-
      (|lowerAt Q A q x|+|upperAt Q Y A q x|)*(h/(x+h)) ≤
      upperCommon Q Y A q x h-lowerCommon Q A q x h := by
  let l := lowerAt Q A q x
  let u := upperAt Q Y A q x
  let l' := lowerAt Q A q (x+h)
  let u' := upperAt Q Y A q (x+h)
  have hl : |l-l'|=|l| * (h/(x+h)) := ratio_endpoint_difference _ hq hx hh
  have hu : |u-u'|=|u| * (h/(x+h)) := ratio_endpoint_difference _ hq hx hh
  have hmax : max l l'≤ l+|l-l'| := max_le (by linarith [abs_nonneg (l-l')]) (by linarith [neg_abs_le (l-l')])
  have hmin : u-|u-u'|≤ min u u' := le_min (by linarith [abs_nonneg (u-u')]) (by linarith [le_abs_self (u-u')])
  have he : u-l=Q*(Y/(x*q))-Q/(x*q) := by dsimp [l,u,lowerAt,upperAt]; ring
  change Q*(Y/(x*q))-Q/(x*q)-(|l|+|u|)*(h/(x+h))≤ min u u'-max l l'
  rw [←he,add_mul,←hl,←hu]
  linarith only [hmax,hmin]

/-- Uniform absolute height of any retained m in the actual interval.
This directly provides (1967) height after the explicit source scale. -/
theorem common_height {Q Y A q x h m : ℝ} (hQ : 0≤ Q) (hY : 1≤ Y) (hq : 0< q) (hx : 0< x) (_hh : 0≤ h)
    (hm : lowerCommon Q A q x h≤ m) (hm' : m≤ upperCommon Q Y A q x h) :
    |m|≤ (Q*Y+|A|)/(x*q) := by
  have hl : lowerAt Q A q x≤ m := (le_max_left _ _).trans hm
  have hu : m≤ upperAt Q Y A q x := hm'.trans (min_le_left _ _)
  have hxq := mul_pos hx hq
  apply abs_le.mpr
  constructor
  · calc
      _ = (-(Q*Y+|A|))/(x*q) := by ring
      _ ≤ lowerAt Q A q x := by
        apply div_le_div_of_nonneg_right _ hxq.le
        have hQY : 0≤ Q*Y := mul_nonneg hQ (by linarith)
        linarith only [hQ,hQY,le_abs_self A]
      _ ≤ _ := hl
  · exact hu.trans (div_le_div_of_nonneg_right (by linarith [neg_abs_le A]) hxq.le)

/-- Direct actual (1967) interval geometry to lower-count inputs. -/
theorem actual_geometry {Q Y A q x h η s P : ℝ} (hQ : 0< Q) (hY : 1≤ Y) (hq : 0< q) (hx : 0< x) (hh : 0≤ h)
    (hLoss : Q/(x*q)+(|lowerAt Q A q x|+|upperAt Q Y A q x|)*(h/(x+h))≤η*Q*(Y/(x*q)))
    (hHeight : (Q*Y+|A|)/(x*q)≤ P^s) :
    (1-η)*Q*(Y/(x*q))≤ upperCommon Q Y A q x h-lowerCommon Q A q x h ∧
    (∀ m : ℝ,lowerCommon Q A q x h≤ m → m≤ upperCommon Q Y A q x h → |m|≤ P^s) := by
  refine ⟨?_,?_⟩
  · have h := common_length_lower (Q:=Q) (Y:=Y) (A:=A) hq hx hh
    nlinarith only [h,hLoss]
  · intro m hm hm'
    exact (common_height hQ.le hY hq hx hh hm hm').trans hHeight

#print axioms common_band
#print axioms common_length_lower
#print axioms common_height
#print axioms actual_geometry
end
end DotJac20261227.StopCommonInterval177
