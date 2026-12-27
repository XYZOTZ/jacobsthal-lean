import Mathlib

open Finset Real
open scoped BigOperators

namespace DotJac20261227.CloudWholeTracking170
noncomputable section

def realParameter (S : Finset ℕ) (label : ℕ→ℝ) (w Y g:ℝ) : ℝ :=
  Real.log Y/Real.log w+g-∑ p∈S,(label p-1/w^10)

theorem real_corrected_error_identity {w Y g : ℝ} (S : Finset ℕ) (label : ℕ→ℝ)
    (hv : 0<Real.log w) (hY : 0<Y) (hpos : ∀ p∈S, 0<p) :
    Real.log w*(realParameter S label w Y g-g-Real.log (Y/(((∏ p∈S,p):ℕ):ℝ))/Real.log w-
      (S.card:ℝ)/w^10) = ∑ p∈S, (Real.log (p:ℝ)-Real.log w*label p) := by
  have hp0 : ∀ p∈S, (0:ℝ)<p := fun p hp=>by exact_mod_cast hpos p hp
  rw [Nat.cast_prod,Real.log_div hY.ne' (prod_pos hp0).ne',
    Real.log_prod (fun p hp=>(hp0 p hp).ne')]
  simp only [realParameter,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  have hw : w≠0 := by rintro rfl; simp at hv
  field_simp [hv.ne',hw]; ring

/-- Uniform drift for the entire ordinary outer tree, *not* restricted to
the special stopping depth ceil(100v). From positive R and a decrement
at least 1/2 (the source actually has D/2), and root ≤3w, the path
has ≤6w steps. Multiplying by Γ=w^-10 is already enough. -/
theorem tracking_whole_tree (S:Finset ℕ) (label:ℕ→ℝ) (w Y g:ℝ)
    (hw:1000≤w) (hv:1≤Real.log w) (hY:0<Y) (hroot:Real.log Y/Real.log w+g≤3*w)
    (hR:0≤realParameter S label w Y g)
    (hpos:∀ p∈S,0<p) (hlabel:∀ p∈S,1≤label p)
    (hlo:∀ p∈S,Real.log w*label p≤Real.log (p:ℝ))
    (hhi:∀ p∈S,Real.log (p:ℝ)≤Real.log w*label p+1/w^20) :
    |realParameter S label w Y g-(Real.log (Y/((∏ p∈S,p:ℕ):ℝ))/Real.log w+g)|≤1 := by
  let v:=Real.log w
  have hw0 : 0<w := by linarith
  have hw1 : 1≤w := by linarith
  have hv0 : 0<v := by dsimp [v]; linarith
  have hw10 : 12*w≤w^10 := by
    have h := pow_le_pow_right₀ hw1 (show 2≤(10:ℕ) by norm_num)
    have h' := mul_le_mul_of_nonneg_right (show 12≤w by linarith) hw0.le
    nlinarith only [h,h']
  have hw20 : w^10≤w^20 := pow_le_pow_right₀ hw1 (by norm_num)
  have hi : 1/w^10≤1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hlen : (S.card:ℝ)/2≤∑ p∈S, (label p-1/w^10) := by
    have h := sum_le_sum (s:=S) (fun p hp=>show (1/2:ℝ)≤label p-1/w^10 by linarith [hi,hlabel p hp])
    simpa only [sum_const,nsmul_eq_mul,mul_one,div_eq_mul_inv,one_mul] using h
  have hdepth : (S.card:ℝ)≤6*w := by
    unfold realParameter at hR
    linarith only [hlen,hR,hroot]
  let err := realParameter S label w Y g-(Real.log (Y/((∏ p∈S,p:ℕ):ℝ))/v+g)
  have he : v*(err-(S.card:ℝ)/w^10)=∑ p∈S,(Real.log (p:ℝ)-v*label p) := by
    convert real_corrected_error_identity (g:=g) S label hv0 hY hpos using 1
    dsimp [err,v]
    ring
  have he0 : 0≤v*(err-(S.card:ℝ)/w^10) := by
    rw [he]
    exact sum_nonneg fun p hp=>sub_nonneg.mpr (hlo p hp)
  have he1 : v*(err-(S.card:ℝ)/w^10) ≤ (S.card:ℝ)/w^20 := by
    rw [he]
    calc
      _≤∑ _p∈S,1/w^20:=sum_le_sum fun p hp=>by linarith [hhi p hp]
      _=_ := by simp [div_eq_mul_inv]
  have hh : (S.card:ℝ)/w^20≤(S.card:ℝ)/w^10 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hw20
  have hh1 : (S.card:ℝ)/w^10≤1/2 := by
    apply (div_le_iff₀ (by positivity : 0<w^10)).mpr
    linarith only [hdepth,hw10]
  have hE : 0≤err-(S.card:ℝ)/w^10 := by
    by_contra! hc
    linarith only [he0,mul_neg_of_pos_of_neg hv0 hc]
  have hE2 : err-(S.card:ℝ)/w^10≤1/2 := by
    by_contra! hc
    linarith only [he1,hh,hh1,mul_lt_mul_of_pos_left hc hv0,
      mul_le_mul_of_nonneg_right hv (by norm_num : (0:ℝ)≤1/2)]
  change |err|≤1
  rw [abs_le]
  constructor
  · linarith [hE,div_nonneg (Nat.cast_nonneg S.card) (show 0≤w^10 by positivity)]
  · linarith only [hE2,hh1]


#print axioms realParameter
#print axioms real_corrected_error_identity
#print axioms tracking_whole_tree
end
end DotJac20261227.CloudWholeTracking170
