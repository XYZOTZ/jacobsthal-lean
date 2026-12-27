import DotJac20261227.StopActualSubsegment177

open Finset Filter
open scoped BigOperators Topology
namespace DotJac20261227.MorningStopTracking1891

noncomputable section

/-- The actual parameter recursively subtracts label(p)-Γ. Because the
prime sequence is strictly decreasing, its indices form a finite set and
the sum is independent of enumeration. -/
def parameter (S : Finset ℕ) (label : ℕ → ℝ) (w Y g : ℝ) : ℝ :=
  Real.log Y/Real.log w + g - ∑ p∈S, (label p - 1/w^10)

theorem parameter_empty (label : ℕ → ℝ) (w Y g : ℝ) :
    parameter ∅ label w Y g = Real.log Y/Real.log w+g := by simp [parameter]

theorem parameter_insert {S : Finset ℕ} {p : ℕ} (hp : p∉S) (label : ℕ → ℝ) (w Y g : ℝ) :
    parameter (insert p S) label w Y g = parameter S label w Y g -(label p-1/w^10) := by
  simp only [parameter,sum_insert hp]; ring

/-- The 1891 bound needed for 1915, from literal per-prime labels, the
product of primes, the root definition and the stopping depth cap. -/
theorem source_tracking {w Y g : ℝ} (S : Finset ℕ) (label : ℕ → ℝ)
    (hw : 1000≤w) (hv : 1≤Real.log w) (hY : 0<Y)
    (hsize : S.card≤⌈100*Real.log w⌉₊)
    (hpos : ∀ p∈S, 0<p)
    (hlo : ∀ p∈S, Real.log w*label p≤Real.log (p:ℝ))
    (hhi : ∀ p∈S, Real.log (p:ℝ)≤Real.log w*label p+1/w^20) :
    |Real.log (Y/(((∏ p∈S, p):ℕ):ℝ))-
      Real.log w*(parameter S label w Y g-g)| ≤ Real.log w := by
  let v := Real.log w
  have hw0 : 0<w := by linarith
  have hw1 : 1≤w := by linarith
  have hv0 : 0<v := by dsimp [v]; linarith
  have hvw : v≤w := by dsimp [v]; linarith [Real.log_le_sub_one_of_pos hw0]
  have hn : (S.card:ℝ)≤101*w := by
    have hm : (S.card:ℝ) ≤ (⌈100*v⌉₊:ℝ) := by exact_mod_cast hsize
    have he := Nat.ceil_lt_add_one (show 0≤100*v by positivity)
    linarith only [hm,he,hvw,hw1]
  have hw10 : 202*w≤w^10 := by
    have hp : w^2≤w^10 := pow_le_pow_right₀ hw1 (by norm_num)
    have hm := mul_le_mul_of_nonneg_right (show 202≤w by linarith) hw0.le
    nlinarith only [hp,hm]
  have hw20 : w^10≤w^20 := pow_le_pow_right₀ hw1 (by norm_num)
  have hz10 : 0<w^10 := by positivity
  have hξ : 1/w^20≤v/w^10 := (one_div_le_one_div_of_le hz10 hw20).trans
    ((div_le_div_iff_of_pos_right hz10).mpr hv)
  let err := fun p:ℕ ↦ Real.log (p:ℝ)-v*(label p-1/w^10)
  have he0 : ∀ p∈S, 0≤err p := by
    intro p hp; dsimp [err]
    have hh : v*label p ≤ Real.log (p:ℝ) := hlo p hp
    nlinarith only [hh,div_nonneg hv0.le hz10.le,show v*(1/w^10)=v/w^10 by ring]
  have he1 : ∀ p∈S, err p≤2*(v/w^10) := by
    intro p hp; dsimp [err]
    have hh : Real.log (p:ℝ)≤v*label p+1/w^20 := hhi p hp
    nlinarith only [hh,hξ,show v*(1/w^10)=v/w^10 by ring]
  have hsum0 : 0≤∑ p∈S, err p := sum_nonneg he0
  have hsum1 : ∑ p∈S, err p ≤v := by
    calc
      _ ≤ ∑ _p∈S, (2*(v/w^10)) := sum_le_sum he1
      _ = (S.card:ℝ)*(2*(v/w^10)) := by simp
      _ ≤ v := by
        have ht : (S.card:ℝ)*2 ≤ w^10 := by linarith only [hn,hw10]
        have hp := mul_le_mul_of_nonneg_right ht hv0.le
        rw [show (S.card:ℝ)*(2*(v/w^10))=((S.card:ℝ)*2*v)/w^10 by ring]
        apply (div_le_iff₀ hz10).mpr
        linarith only [hp,mul_comm (w^10) v]
  have hp0 : ∀ p∈S, (0:ℝ)<p := fun p hp ↦ by exact_mod_cast hpos p hp
  rw [Nat.cast_prod,Real.log_div hY.ne' (prod_pos hp0).ne',
    Real.log_prod (fun p hp ↦ (hp0 p hp).ne')]
  have heq : Real.log Y-(∑ p∈S, Real.log (p:ℝ))-
      v*(parameter S label w Y g-g) = -(∑ p∈S, err p) := by
    simp only [parameter,err,Finset.sum_sub_distrib,←Finset.mul_sum]
    change Real.log Y-_ - v*((Real.log Y/v+g-_) -g) = _
    have hYY : v*(Real.log Y/v)=Real.log Y := by field_simp [hv0.ne']
    linear_combination -hYY
  change |Real.log Y-(∑ p∈S, Real.log (p:ℝ))-v*(parameter S label w Y g-g)|≤v
  rw [heq,abs_neg,abs_of_nonneg hsum0]
  exact hsum1

#print axioms parameter_empty
#print axioms parameter_insert
#print axioms source_tracking
end
end DotJac20261227.MorningStopTracking1891