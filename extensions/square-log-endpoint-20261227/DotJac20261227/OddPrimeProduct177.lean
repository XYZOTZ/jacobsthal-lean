import Mathlib
namespace DotJac20261227.OddPrimeProduct177
open Finset
open scoped BigOperators Classical
noncomputable section

def β (p : ℕ) : ℝ := ((p:ℝ)-1)⁻¹
def base (p : ℕ) : ℝ := 1-(p:ℝ)⁻¹
def correction (p : ℕ) : ℝ := 1-((p:ℝ)-1)⁻¹^2
def W (S : Finset ℕ) : ℝ := ∏ p∈S,(1-β p)
def U (S : Finset ℕ) : ℝ := ∏ p∈S,(1+β p)
def Λ (S : Finset ℕ) : ℝ := ∑ p∈S,β p

theorem correction_factor {p : ℕ} (hp : 3≤p) :
    1-β p=base p*correction p := by
  have hp' : (3:ℝ)≤p := by exact_mod_cast hp
  have h0 : (p:ℝ)≠0 := by linarith
  have h1 : (p:ℝ)-1≠0 := by linarith
  unfold β base correction
  field_simp [h0,h1]
  ring

theorem β_bounds {p : ℕ} (hp : 3≤p) : 0<β p ∧ β p≤1/2 := by
  have hp' : (3:ℝ)≤p := by exact_mod_cast hp
  unfold β
  exact ⟨inv_pos.mpr (by linarith),
    by rw [←one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem base_bounds {p : ℕ} (hp : 2≤p) : 0<base p ∧ base p≤1 := by
  have hp' : (2:ℝ)≤p := by exact_mod_cast hp
  unfold base
  have hi : 0<(p:ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have h1 : (p:ℝ)⁻¹≤1/2 := by
    rw [←one_div]
    exact one_div_le_one_div_of_le (by norm_num) hp'
  constructor <;> linarith

theorem correction_bounds {p : ℕ} (hp : 3≤p) :
    0<correction p ∧ correction p≤1 := by
  have hh := β_bounds hp
  change 0<1-β p^2 ∧ 1-β p^2≤1
  have hs := pow_le_pow_left₀ hh.1.le hh.2 2
  constructor <;> nlinarith [sq_nonneg (β p)]

theorem plus_factor {p : ℕ} (hp : 3≤p) : (1+β p)*base p=1 := by
  have hp' : (3:ℝ)≤p := by exact_mod_cast hp
  have h0 : (p:ℝ)≠0 := by linarith
  have h1 : (p:ℝ)-1≠0 := by linarith
  unfold β base
  field_simp [h0,h1]
  ring

/-- Exact telescoping correction product over every integer n=2,…,N+1.
This avoids analytic summability, any infinite product, or the twin-prime
constant as an imported assumption for the required lower bound. -/
theorem correction_telescopes (N : ℕ) :
    (∏ k∈range N, correction (k+3)) = ((N:ℝ)+2)/(2*((N:ℝ)+1)) := by
  induction N with
  | zero => simp [correction]
  | succ N ih =>
      have he : correction (N+3) = 1-((N:ℝ)+2)⁻¹^2 := by
        unfold correction
        rw [show ((N+3:ℕ):ℝ)-1=(N:ℝ)+2 by push_cast; ring]
      rw [prod_range_succ,ih,he]
      push_cast
      have h1 : (N:ℝ)+1≠0 := by positivity
      have h2 : (N:ℝ)+2≠0 := by positivity
      have he2 : ((N:ℝ)+1)+1=(N:ℝ)+2 := by ring
      simp only [he2]
      field_simp [h1,h2]
      ring

/-- Multiplying additional numbers in [0,1] can only decrease the product. -/
theorem subset_product_lower {ι : Type*} [DecidableEq ι] (S T : Finset ι)
    (hST : S⊆T) (f : ι→ℝ) (hf : ∀ t∈T,0≤f t ∧ f t≤1) :
    (∏ t∈T,f t)≤∏ t∈S,f t := by
  exact prod_le_prod_of_subset_of_le_one₀ hST
    (fun t ht ↦ (hf t ht).1) (fun t ht _ ↦ (hf t ht).2)

/-- Every finite set of integers p≥3, not merely primes, has correction
product ≥1/2, uniformly in its cutoff and cardinality. -/
theorem correction_uniform (S : Finset ℕ) (P : ℕ)
    (hS : ∀ p∈S,3≤p ∧ p<P) :
    (1/2:ℝ)≤∏ p∈S,correction p := by
  let T := (range P).image (fun k : ℕ ↦ k+3)
  have hST : S⊆T := by
    intro p hp
    obtain ⟨h3,hP⟩ := hS p hp
    exact mem_image.mpr ⟨p-3,mem_range.mpr (by omega),by omega⟩
  have hT (p : ℕ) (hp : p∈T) : 0≤correction p ∧ correction p≤1 := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
    have hh := correction_bounds (show 3≤k+3 by omega)
    exact ⟨hh.1.le,hh.2⟩
  have hprod := subset_product_lower S T hST correction hT
  have he : (∏ p∈T,correction p)=(∏ k∈range P,correction (k+3)) := by
    unfold T
    rw [prod_image (fun a ha b hb he ↦ by omega)]
  rw [he,correction_telescopes] at hprod
  refine (show (1/2:ℝ)≤((P:ℝ)+2)/(2*((P:ℝ)+1)) from ?_).trans hprod
  apply (le_div_iff₀ (by positivity : 0<2*((P:ℝ)+1))).mpr
  linarith

def allPrimes (P : ℕ) : Finset ℕ := (range P).filter Nat.Prime

def primeBase (P : ℕ) : ℝ := ∏ p∈allPrimes P,base p

theorem primeBase_pos (P : ℕ) : 0<primeBase P := by
  unfold primeBase
  exact prod_pos fun p hp ↦ (base_bounds (mem_filter.mp hp).2.two_le).1

theorem base_subset (S : Finset ℕ) (P : ℕ)
    (hS : ∀ p∈S,p.Prime ∧ 3≤p ∧ p<P) :
    primeBase P≤∏ p∈S,base p := by
  apply subset_product_lower S (allPrimes P)
  · intro p hp
    exact mem_filter.mpr ⟨mem_range.mpr (hS p hp).2.2,(hS p hp).1⟩
  · intro p hp
    have hh := base_bounds (mem_filter.mp hp).2.two_le
    exact ⟨hh.1.le,hh.2⟩

/-- Uniform exact Mertens-comparison reduction, valid for every subset.
No limiting theorem or infinite Euler product is assumed. -/
theorem W_lower (S : Finset ℕ) (P : ℕ)
    (hS : ∀ p∈S,p.Prime ∧ 3≤p ∧ p<P) :
    primeBase P/2≤W S := by
  have he : W S=(∏ p∈S,base p)*(∏ p∈S,correction p) := by
    unfold W
    rw [←prod_mul_distrib]
    exact prod_congr rfl (fun p hp ↦ correction_factor (hS p hp).2.1)
  rw [he]
  have hc := correction_uniform S P (fun p hp ↦ (hS p hp).2)
  have hb := base_subset S P hS
  calc
    _ = primeBase P*(1/2:ℝ) := by ring
    _ ≤ _ := mul_le_mul hb hc (by norm_num) (prod_nonneg
      (fun p hp ↦ (base_bounds (by have := (hS p hp).2.1;omega)).1.le))

theorem U_upper (S : Finset ℕ) (P : ℕ)
    (hS : ∀ p∈S,p.Prime ∧ 3≤p ∧ p<P) :
    U S≤(primeBase P)⁻¹ := by
  have he : U S*(∏ p∈S,base p)=1 := by
    unfold U
    rw [←prod_mul_distrib]
    exact prod_eq_one (fun p hp ↦ plus_factor (hS p hp).2.1)
  have h0 : 0<primeBase P := primeBase_pos P
  have hU : 0≤U S := prod_nonneg (fun p hp ↦ by
    have hh := (β_bounds (hS p hp).2.1).1
    linarith)
  rw [←one_div]
  apply (le_div_iff₀ h0).mpr
  have hn := mul_le_mul_of_nonneg_left (base_subset S P hS) hU
  exact hn.trans_eq he

/-- Λ≤2 log U via log(1+x)≥x/(1+x) for 0≤x≤1/2.
Only elementary logarithm inequalities, independent of primality. -/
theorem Λ_log_U (S : Finset ℕ) (hS : ∀ p∈S,3≤p) :
    Λ S≤2*Real.log (U S) := by
  unfold Λ U
  rw [Real.log_prod (fun p hp ↦ by
    have hh := (β_bounds (hS p hp)).1
    linarith),mul_sum]
  apply sum_le_sum
  intro p hp
  have ⟨h0,hhalf⟩ := β_bounds (hS p hp)
  have hden : 0<1+β p := by linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hden)
  rw [Real.log_inv] at hl
  have he : (1+β p)⁻¹-1 = -(β p/(1+β p)) := by field_simp [hden.ne']; ring
  rw [he] at hl
  have hβ : β p≤2*(β p/(1+β p)) := by
    rw [←mul_div_assoc]
    apply (le_div_iff₀ hden).mpr
    nlinarith [mul_nonneg h0.le (show 0≤1-β p by linarith)]
  linarith

#print axioms correction_telescopes
#print axioms correction_uniform
#print axioms W_lower
#print axioms U_upper
#print axioms Λ_log_U
end
end DotJac20261227.OddPrimeProduct177

