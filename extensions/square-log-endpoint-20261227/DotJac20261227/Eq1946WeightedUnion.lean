import DotJac20261227.Eq1946RelativeMoments

open Finset
open scoped BigOperators
namespace DotJac20261227.Eq1946WeightedUnion
noncomputable section
open DotJac20261227.Eq1946RelativeMoments DotJac20261227.Eq232FiniteTests
set_option maxHeartbeats 5000000

/-- Weighted Markov applies to actual finite positive measures without a
normalization hypothesis. -/
theorem weighted_markov {Ω : Type*} (S : Finset Ω) (ν X : Ω→ℝ) (T : ℝ) (k : ℕ)
    (hν : ∀ω∈S,0≤ν ω) (hX : ∀ω∈S,0≤X ω) (hT : 0≤T) :
    massEvent S ν (fun ω=>T<X ω)*T^k ≤ integ S ν (fun ω=>X ω^k) := by
  classical
  unfold massEvent integ
  rw [sum_mul]
  apply sum_le_sum
  intro ω hω
  by_cases h : T<X ω
  · simp only [h,ite_true,mul_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT h.le _) (hν ω hω)
  · simp only [h,ite_false,mul_zero,zero_mul]
    exact mul_nonneg (hν ω hω) (pow_nonneg (hX ω hω) _)

theorem weighted_union {Ω I : Type*} (S : Finset Ω) (ν : Ω→ℝ) (L : Finset I) (E : I→Ω→Prop)
    (hν : ∀ω∈S,0≤ν ω) :
    massEvent S ν (fun ω=>∃i∈L,E i ω)≤∑i∈L,massEvent S ν (E i) := by
  classical
  unfold massEvent integ
  rw [sum_comm]
  apply sum_le_sum
  intro ω hω
  by_cases h : ∃i∈L,E i ω
  · obtain ⟨i,hi,he⟩:=h
    have hp := single_le_sum (s:=L) (f:=fun i=>ν ω*(if E i ω then 1 else 0))
      (fun i _=>mul_nonneg (hν ω hω) (by split_ifs <;> norm_num)) hi
    have hx : ∃i∈L,E i ω := ⟨i,hi,he⟩
    simpa only [hx,he,ite_true] using hp
  · simp only [h,ite_false,mul_zero]
    exact sum_nonneg (fun i _=>mul_nonneg (hν ω hω) (by split_ifs <;> norm_num))

theorem weighted_two {Ω : Type*} (S : Finset Ω) (ν : Ω→ℝ) (E F : Ω→Prop)
    (hν : ∀ω∈S,0≤ν ω) :
    massEvent S ν (fun ω=>E ω ∨ F ω)≤ massEvent S ν E+massEvent S ν F := by
  classical
  unfold massEvent integ
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro ω hω
  by_cases he : E ω <;> by_cases hf : F ω <;> simp [he,hf,hν ω hω]

/-- Finite test union version of Lemma 232 for non-uniform finite positive
measures. The weaker source exponent 968 in (1946) still suffices. -/
theorem approx_test_budget {Ω B T K : Type*} [DecidableEq T] [DecidableEq K]
    (S : Finset Ω) (ν : Ω→ℝ) (bs : Finset B) (ts : Finset T) (bands : Finset K)
    (band : T→K) (index : K→ℕ) (W : B→Ω→ℝ) (a : B→ℝ) (Y : T→Ω→ℝ)
    (k : T→ℕ) (M w : ℝ) (hM : 0<M) (hw : 1≤w) (hν : ∀ω∈S,0≤ν ω)
    (hY : ∀j∈ts,∀ω∈S,0≤Y j ω)
    (hvar : ∀i∈bs,integ S ν (fun ω=>(W i ω-a i)^2)≤6*M^2/w^968)
    (hmom : ∀j∈ts,integ S ν (fun ω=>Y j ω^(k j))≤2*(M*w^23)^(k j))
    (hmaps : ∀j∈ts,band j∈bands) (hbs : (bs.card:ℝ)≤w^2) (hb : (bands.card:ℝ)≤w^2)
    (hn : ∀l∈bands,((ts.filter (band ·=l)).card:ℝ)≤w^(2*(index l+1)))
    (hk : ∀j∈ts,1000*(index (band j)+1)≤k j) :
    massEvent S ν (fun ω=>(∃i∈bs,M/w^6 < |W i ω-a i|) ∨ (∃j∈ts,M*w^25<Y j ω))≤8/w^500 := by
  classical
  have wp : 0<w := lt_of_lt_of_le zero_lt_one hw
  have hW (i : B) (hi : i∈bs) : massEvent S ν (fun ω=>M/w^6 < |W i ω-a i|) ≤ 6/w^956 := by
    have h:=weighted_markov S ν (fun ω=>|W i ω-a i|) (M/w^6) 2 hν (fun ω _=>abs_nonneg _) (by positivity)
    simp only [sq_abs] at h
    apply le_of_mul_le_mul_right _ (show 0<(M/w^6)^2 by positivity)
    calc
      _ ≤ 6*M^2/w^968 := h.trans (hvar i hi)
      _ = _ := by field_simp
  have hH (j : T) (hj : j∈ts) : massEvent S ν (fun ω=>M*w^25<Y j ω)≤2/w^(2*k j) := by
    have h:=weighted_markov S ν (Y j) (M*w^25) (k j) hν (hY j hj) (by positivity)
    apply le_of_mul_le_mul_right _ (show 0<(M*w^25)^(k j) by positivity)
    calc
      _ ≤ 2*(M*w^23)^(k j) := h.trans (hmom j hj)
      _ = _ := by
        rw [mul_pow,mul_pow,div_mul_eq_mul_div]
        apply (eq_div_iff (pow_pos wp _).ne').mpr
        calc
          _ = 2*M^(k j)*((w^23)^(k j)*(w^2)^(k j)) := by rw [pow_mul];ring
          _ = _ := by rw [←mul_pow,←pow_add];ring
  have hn' : ∑j∈ts,1/w^(2*k j)≤(bands.card:ℝ)/w^998 := by
    calc
      _ = ∑l∈bands,∑j∈ts.filter (band ·=l),1/w^(2*k j) := (sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑_l∈bands,1/w^998 := by
        apply sum_le_sum
        intro l hl
        exact one_band _ w hw (index l) k (hn l hl) (fun j hj=>by have he:=(mem_filter.mp hj).2; simpa only [←he] using hk j (mem_filter.mp hj).1)
      _ = _ := by simp [div_eq_mul_inv]
  have sparse (b : ℝ) (hb' : b≤w^2) (e : ℕ) (he : 502≤e) : b/w^e≤1/w^500 := by
    apply (div_le_div_iff₀ (pow_pos wp e) (pow_pos wp 500)).mpr
    rw [one_mul]
    calc
      _ ≤ w^2*w^500 := mul_le_mul_of_nonneg_right hb' (pow_pos wp 500).le
      _ = w^502 := by ring
      _ ≤ _ := pow_le_pow_right₀ hw he
  have hWsum : ∑i∈bs,massEvent S ν (fun ω=>M/w^6 < |W i ω-a i|) ≤ 6/w^500 := by
    calc
      _ ≤ ∑_i∈bs,6/w^956 := sum_le_sum hW
      _ = 6*((bs.card:ℝ)/w^956) := by simp only [sum_const,nsmul_eq_mul];ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (sparse _ hbs 956 (by decide)) (by norm_num)).trans_eq (by ring)
  have hHsum : ∑j∈ts,massEvent S ν (fun ω=>M*w^25<Y j ω) ≤ 2/w^500 := by
    calc
      _ ≤ ∑j∈ts,2/w^(2*k j) := sum_le_sum hH
      _ = 2*(∑j∈ts,1/w^(2*k j)) := by rw [mul_sum];apply sum_congr rfl;intro j _;ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hn'.trans (sparse _ hb 998 (by decide))) (by norm_num)).trans_eq (by ring)
  apply (weighted_two S ν _ _ hν).trans
  apply (add_le_add ((weighted_union S ν bs _ hν).trans hWsum) ((weighted_union S ν ts _ hν).trans hHsum)).trans_eq
  ring

end
end DotJac20261227.Eq1946WeightedUnion
#print axioms DotJac20261227.Eq1946WeightedUnion.weighted_markov
#print axioms DotJac20261227.Eq1946WeightedUnion.weighted_union
#print axioms DotJac20261227.Eq1946WeightedUnion.approx_test_budget