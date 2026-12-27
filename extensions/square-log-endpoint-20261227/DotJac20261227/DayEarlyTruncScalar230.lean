import Mathlib

open Real Finset
open scoped BigOperators
namespace DotJac20261227.DayEarlyTruncScalar230
noncomputable section
open Classical

/-- Finite suffix Abel bound (1927). No assumption on individual cost
increments: only actual suffix upper bounds, nonnegative increasing
weights and their maximum. -/
theorem abel_suffix (n:ℕ) (q d:ℕ→ℝ) (Q B:ℝ) (hQ:0≤ Q)
    (hq:∀i <  n,0≤ q i ∧ q i ≤  Q)
    (hm:∀i j:ℕ,i ≤  j→j <  n→q i ≤  q j)
    (hs:∀k ≤  n,∑j∈range (n-k),d (k+j)≤ B) :
    ∑j∈range n,q j*d j ≤  Q*B := by
  induction n generalizing q d Q B with
  | zero =>
      simp only [range_zero,sum_empty]
      have hB:0≤ B:=by simpa using hs 0 le_rfl
      exact mul_nonneg hQ hB
  | succ n ih =>
      let q0:=q 0
      let q':ℕ→ℝ:=fun j=>q (j+1)-q0
      let d':ℕ→ℝ:=fun j=>d (j+1)
      have hq00:0≤ q0:=(hq 0 (by omega)).1
      have hq0Q:q0≤ Q:=(hq 0 (by omega)).2
      have hq' : ∀i <  n,0≤ q' i ∧ q' i ≤  Q-q0:=by
        intro i hi
        refine ⟨sub_nonneg.mpr (hm 0 (i+1) (by omega) (by omega)),?_⟩
        exact sub_le_sub_right (hq (i+1) (by omega)).2 q0
      have hm' : ∀i j:ℕ,i ≤  j→j <  n→q' i ≤  q' j:=by
        intro i j hij hj
        exact sub_le_sub_right (hm (i+1) (j+1) (by omega) (by omega)) q0
      have hs' : ∀k ≤  n,∑j∈range (n-k),d' (k+j)≤ B:=by
        intro k hk
        have hh:=hs (k+1) (by omega)
        rw [show n+1-(k+1)=n-k by omega] at hh
        apply le_trans _ hh
        apply le_of_eq
        apply sum_congr rfl
        intro j _
        dsimp [d']
        congr 1
        omega
      have htail := ih q' d' (Q-q0) B (sub_nonneg.mpr hq0Q) hq' hm' hs'
      have h0 : ∑j∈range (n+1),d j ≤  B:=by simpa only [Nat.sub_zero,Nat.zero_add] using hs 0 (by omega)
      have hdecomp : (∑j∈range (n+1),q j*d j)=
          q0*(∑j∈range (n+1),d j)+(∑j∈range n,q' j*d' j):=by
        -- exact linearity in the tail weights
        have htailEq : (∑j∈range n,q (j+1)*d (j+1))=
            (∑j∈range n,q0*d (j+1))+(∑j∈range n,q' j*d' j):=by
          rw [←sum_add_distrib]
          apply sum_congr rfl
          intro j _
          dsimp [q',d',q0]
          ring
        have hL:=sum_range_succ' (fun j=>q j*d j) n
        have hR:=sum_range_succ' d n
        rw [hL,hR,htailEq,mul_add,mul_sum]
        dsimp [q0]
        ring
      rw [hdecomp]
      linarith only [mul_le_mul_of_nonneg_left h0 hq00,htail]

def weightAt (v l:ℝ) := 1-(13*log v+l)/v
def primitive (v l:ℝ) := l-(13*log v*l+l^2/2)/v

/-- Exact source linear quadrature identity at one radius reduction. -/
theorem one_quadrature {v a b:ℝ} (hv:0< v) :
    weightAt v a*(a-b)=primitive v a-primitive v b-(a-b)^2/(2*v) := by
  unfold weightAt primitive
  field_simp [hv.ne']
  ring

theorem quadrature_sum (n:ℕ) (v:ℝ) (l:ℕ→ℝ) (hv:0< v) :
    (∑j∈range n,weightAt v (l j)*(l j-l (j+1)))=
      primitive v (l 0)-primitive v (l n)-
        (∑j∈range n,(l j-l (j+1))^2)/(2*v) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sum_range_succ,sum_range_succ,ih,one_quadrature hv]
      ring

/-- Since legal costs are ≤.71 and there are at most 9v steps, the
quadratic correction in (1928) is uniformly ≤3 (not a growing error). -/
theorem bounded_quadrature_error (n:ℕ) (v:ℝ) (l:ℕ→ℝ)
    (hv:0< v) (hn:(n:ℝ)≤9*v)
    (hg:∀j <  n,0≤ l j-l (j+1) ∧ l j-l (j+1)≤71/100) :
    (∑j∈range n,weightAt v (l j)*(l j-l (j+1)))≥
      primitive v (l 0)-primitive v (l n)-3 := by
  rw [quadrature_sum n v l hv]
  have hsum : (∑j∈range n,(l j-l (j+1))^2)≤(n:ℝ)*(71/100:ℝ)^2:=by
    calc
      _≤∑_j∈range n,(71/100:ℝ)^2:=sum_le_sum (fun j hj=>
        pow_le_pow_left₀ (hg j (mem_range.mp hj)).1 (hg j (mem_range.mp hj)).2 2)
      _=_:=by simp
  have hbound : (∑j∈range n,(l j-l (j+1))^2)/(2*v)≤3:=by
    apply (div_le_iff₀ (show 0<2*v by positivity)).mpr
    nlinarith only [hsum,mul_le_mul_of_nonneg_right hn (show 0≤(71/100:ℝ)^2 by positivity)]
  linarith only [hbound]

/-- Deterministic contradiction at the split prefix. Inputs are true
Abel-bound costs, terminal radius quadrature budget, and numerical slack.
This applies to every point of a beta interval rectangle; the measure
embedding remains separate. -/
theorem prefix_rate_grows {n:ℕ} {v μ ε lam A Qquad :ℝ}
    (_hv:0< v) (hμ:0<μ) (_hε:0<ε)
    (q cost:ℕ→ℝ) (hQ:∀i <  n,0≤ q i ∧ q i ≤ 1)
    (hmono:∀i j:ℕ,i ≤  j→j <  n→q i ≤  q j)
    (hs:∀k ≤  n,∑j∈range (n-k),(cost (k+j)-μ)≤ε*v)
    (hquadrature:Qquad ≤ ∑j∈range n,q j*cost j)
    (hslack:μ*(lam*v+2*A+1)+ε*v <  Qquad)
    (P:ℝ) (hP:(∑j∈range n,q j)-1≤ P) :
    lam*v+2*A <  P := by
  have hab:=abel_suffix n q (fun j=>cost j-μ) 1 (ε*v) (by norm_num) hQ hmono hs
  have he : (∑j∈range n,q j*(cost j-μ))=
      (∑j∈range n,q j*cost j)-μ*(∑j∈range n,q j):=by
    simp_rw [mul_sub,sum_sub_distrib,←sum_mul]
    rw [mul_comm μ]
  rw [he,one_mul] at hab
  by_contra! hbad
  have hqsum : ∑j∈range n,q j ≤ lam*v+2*A+1:=by
    linarith only [hP,hbad]
  nlinarith only [hquadrature,hab,hslack,mul_le_mul_of_nonneg_left hqsum hμ.le]

#print axioms abel_suffix
#print axioms one_quadrature
#print axioms quadrature_sum
#print axioms bounded_quadrature_error
#print axioms prefix_rate_grows
end
end DotJac20261227.DayEarlyTruncScalar230




