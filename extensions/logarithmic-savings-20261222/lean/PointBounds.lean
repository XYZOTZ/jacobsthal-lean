import AlignedEnvelope
import LocalLeibniz
open Real Set MeasureTheory Filter
namespace JacobsthalQueue.Fixed
open Flow
noncomputable section

def PointWindow (Q : Pair) (ref : Bool→ℝ→ℝ) (D b r M : ℝ) :=
  ∀ t : ℝ, 0≤t → r-D≤t → (∀ i, |Q i t b-1/b|≤M) ∧
    (b≤t → ∀ i, |ref i (t/b)/b-1/b|≤M)

private theorem prod_bound {w u v z M r : ℝ} (hw : |w|≤r^2) (hu : |u-z|≤M) (hv : |v-z|≤M) :
    |w*(u-v)|≤2*r^2*M := by
  rw [abs_mul]
  have h := abs_sub_le u z v
  rw [abs_sub_comm z v] at h
  exact (mul_le_mul hw (show |u-v|≤2*M by linarith) (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)

private theorem divided_bound {w b r : ℝ} (hb : 1≤b) (hw : |w|≤r^2) : |w/b|≤r^2 := by
  rw [abs_div,abs_of_pos (zero_lt_one.trans_le hb)]
  exact (div_le_self (abs_nonneg _) hb).trans hw

theorem four_point_bounds {Q : Pair} {ref : Bool→ℝ→ℝ} {D b r M : ℝ} (hb : b∈Icc 1 D)
    (hr : 0≤r) (hm : 0≤M) (h : PointWindow Q ref D b r M) :
    |cutE Q (ref false) r b|≤2*r^2*M ∧ |cutO Q (ref true) r b|≤2*r^2*M ∧
    |derivE Q (ref false) (ref true) r b|≤4*r^2*M ∧
    |derivO Q (ref false) (ref true) r b|≤4*r^2*M := by
  have hb0 := zero_lt_one.trans_le hb.1
  have pos : 0≤2*r^2*M := by positivity
  have pos' : 0≤4*r^2*M := by positivity
  have hself := h r hr (by linarith [hb.1,hb.2])
  have hs0 : |massW b r|≤r^2 := by
    unfold massW; rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact (div_le_self (sq_nonneg _) (one_le_pow₀ hb.1))
  have hs1 (hbr : b≤r) : |wt b r|≤r^2 := by
    unfold wt; apply abs_le.mpr
    have hq := div_nonneg (sq_nonneg r) (sq_nonneg b)
    have hh : r^2/b^2≤r^2 := div_le_self (sq_nonneg _) (one_le_pow₀ hb.1)
    constructor <;> linarith [one_le_pow₀ (hb.1.trans hbr) (n:=2)]
  have wE (he : 2*b≤r) : |weightE r b|≤r^2 := by
    have eq : weightE r b=r*(r-2*b)/b := by unfold weightE;field_simp[hb0.ne'] <;> ring
    rw [eq,abs_of_nonneg (div_nonneg (mul_nonneg hr (sub_nonneg.mpr he)) hb0.le)]
    exact (div_le_self (mul_nonneg hr (sub_nonneg.mpr he)) hb.1).trans (by nlinarith [mul_nonneg hr hb0.le])
  have wO (ho : b≤r) : |weightO r b|≤r^2 := by
    have eq : weightO r b=(r-b)^2/b := by unfold weightO;field_simp[hb0.ne'] <;> ring
    rw [eq,abs_of_nonneg (div_nonneg (sq_nonneg _) hb0.le)]
    exact (div_le_self (sq_nonneg _) hb.1).trans (by nlinarith [mul_nonneg hb0.le (show 0≤2*r-b by linarith)])
  constructor
  · by_cases he : 2*b<r
    · rw [cutE,if_pos he]
      exact prod_bound (wE he.le) (hself.1 false) (hself.2 (by linarith) false)
    · simpa [cutE,he] using pos
  constructor
  · by_cases ho : b<r
    · rw [cutO,if_pos ho]
      exact prod_bound (wO ho.le) (hself.2 ho.le true) (hself.1 true)
    · simpa [cutO,ho] using pos
  constructor
  · by_cases he : 2*b<r
    · rw [derivE,if_pos he]
      have h₁ : |dWeightE Q (fun x => ref false (x/b)/b) b r|≤2*r^2*M := by
        apply prod_bound (z:=1/b) (by simpa using hs0) (hself.1 false) (hself.2 (by linarith) false)
      have h₂ : |dSourceE Q (fun x => ref true (x/b)/b) b r|≤2*r^2*M := by
        apply prod_bound (z:=1/b) (divided_bound hb.1 (wE he.le))
        · exact (h (r-b) (by linarith) (by linarith [hb.2])).2 (by linarith) true
        · exact (h (r-b+1) (by linarith) (by linarith [hb.2])).1 true
      exact (abs_add_le ..).trans (by linarith only [h₁,h₂])
    · simpa [derivE,he] using pos'
  · have h₁ : |if b<r then dWeightO Q (fun x => ref true (x/b)/b) b r else 0|≤2*r^2*M := by
      split_ifs with ho
      · apply prod_bound (z:=1/b) (by simpa using hs1 ho.le) (hself.2 ho.le true) (hself.1 true)
      · simpa using pos
    have h₂ : |if 3*b<r then dSourceO Q (fun x => ref false (x/b)/b) b r else 0|≤2*r^2*M := by
      split_ifs with ho
      · apply prod_bound (z:=1/b) (divided_bound hb.1 (wO (by linarith)))
        · have hf := (h (r-b+1) (by linarith) (by linarith [hb.2])).1 false
          refine le_trans ?_ hf
          simpa only [max_eq_left (show 0≤1/b by positivity)] using
             (abs_max_sub_max_le_abs (Q false (r-b+1) b) (1/b) 0)
        · exact (h (r-b) (by linarith) (by linarith [hb.2])).2 (by linarith) false
      · simpa using pos
    unfold derivO
    exact (abs_add_le ..).trans (by linarith only [h₁,h₂])
end
end JacobsthalQueue.Fixed