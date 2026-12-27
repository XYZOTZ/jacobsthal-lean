import DotJac20261227.StopActualTUpper177
import DotJac20261227.SelbergUpperTwo177

open scoped BigOperators
namespace DotJac20261227.StopUpperOriginal177
open StopActualTUpper177 StopJointLower177 SelbergUpperTwo177 OddPrimeProduct177

/-- Actual right half of (1965), including the O(1) integer endpoints.
The exact margin 1.999 from the true optimized Selberg bound absorbs
floor(Y/(pq'))+1, with real J_p=Y/(p q'). -/
theorem uniform_original_actualT_upper :
    ∃ P₀ : ℝ, ∀ P Q Y p q' : ℕ, P₀≤(P:ℝ) → 0<Q → Q<P →
      p.Prime → P≤p → 0<q' → (∀ t∈q'.primeFactors,P≤t) →
      (P:ℝ)^2≤(Y:ℝ)/((p*q':ℕ):ℝ) → ∀ (A : ℤ) (a : ℕ→ℤ),
      ((actualT Q Y P p q' A a).card:ℝ)≤
        2*((Y:ℝ)/((p*q':ℕ):ℝ))*primeBase P := by
  obtain ⟨P₁,hupper⟩ := actual_upper_lt_1999
  refine ⟨max P₁ 100,?_⟩
  intro P Q Y p q' hP hQ hQP hp hpP hq hqmin hJ A a
  obtain ⟨r,hr⟩ := actualT_le_cutoff Q Y P p q' A a hQ hQP hp hpP hq hqmin
  let D := p*q'
  let J : ℝ := (Y:ℝ)/(D:ℝ)
  let K : ℕ := Y/D+1
  have hD : 0<D := Nat.mul_pos hp.pos hq
  have hD' : (0:ℝ)<D := by exact_mod_cast hD
  have hP100 : (100:ℝ)≤P := (le_max_right _ _).trans hP
  have hJbig : (10000:ℝ)≤J := by
    change (P:ℝ)^2≤J at hJ
    nlinarith only [hJ,hP100,sq_nonneg ((P:ℝ)-100)]
  have hKle : (K:ℝ)≤J+1 := by
    dsimp [K]
    rw [Nat.cast_add,Nat.cast_one]
    have hfloor : ((Y/D:ℕ):ℝ)≤J := by
      change ((Y/D:ℕ):ℝ)≤(Y:ℝ)/(D:ℝ)
      apply (le_div_iff₀ hD').mpr
      exact_mod_cast Nat.div_mul_le_self Y D
    linarith only [hfloor]
  have hKgt : J<(K:ℝ) := by
    have hm : ((Y%D:ℕ):ℝ)<D := by exact_mod_cast Nat.mod_lt Y hD
    have he : (Y:ℝ)=((Y/D:ℕ):ℝ)*(D:ℝ)+(Y%D:ℕ) := by
      exact_mod_cast (show Y = (Y/D)*D+Y%D by simpa [Nat.mul_comm] using (Nat.div_add_mod Y D).symm)
    dsimp [K,J]
    rw [Nat.cast_add,Nat.cast_one]
    apply (div_lt_iff₀ hD').mpr
    nlinarith only [he,hm]
  have hKP : P^2≤K := by exact_mod_cast hJ.trans hKgt.le
  have hcount := hupper P K ((le_max_left _ _).trans hP) hKP r
  have hR : ((actualT Q Y P p q' A a).card:ℝ)≤
      ((OAI.Erdos970.NumberTheoryLean.LargePrimeDeletion.cutoffSurvivors K (P-1) r).card:ℝ) := by exact_mod_cast hr
  calc
    _≤_ := hR
    _≤(1999/1000:ℝ)*(K:ℝ)*primeBase P := hcount
    _≤2*J*primeBase P := by
      apply mul_le_mul_of_nonneg_right _ (primeBase_pos P).le
      linarith only [hKle,hJbig]
    _=_ := rfl

#print axioms uniform_original_actualT_upper
end DotJac20261227.StopUpperOriginal177
