import SampleLaw
open Finset
open scoped BigOperators
namespace JacobsthalQueue.Sampling
noncomputable section
variable {Ω P : Type*} [Fintype Ω] [Fintype P] [DecidableEq P] {m : ℕ}
theorem avg_sum {α : Type*} (μ : Ω→ℝ) (s : Finset α) (f : α→Ω→ℝ) :
    avg μ (fun z => ∑ i∈s,f i z)=∑ i∈s,avg μ (f i) := by
  simp only [avg,Finset.mul_sum]; rw [Finset.sum_comm]
theorem avg_scale (μ f : Ω→ℝ) (c : ℝ) : avg μ (fun z => c*f z)=c*avg μ f := by
  simp only [avg,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro z _;ring
theorem center (μ X : Ω→ℝ) (h : ∑ z,μ z=1) (a : ℝ) (hX : avg μ X=a) :
    avg μ (fun z => (X z-a)^2)=avg μ (fun z=>X z*X z)-a^2 := by
  have eq (z : Ω) : μ z*(X z-a)^2=μ z*(X z*X z)-(2*a)*(μ z*X z)+a^2*μ z := by ring
  unfold avg at *
  simp only [eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,h,hX]
  ring

def pathWeight (w : P→ℝ) (x : Fin m→P) := ∏ j,w (x j)
def sample (rows : Finset (Fin m→P)) (w Δ : P→ℝ) (ω : Pick m P) :=
    ∑ x∈rows,pathWeight w x * score Δ x ω
def total (rows : Finset (Fin m→P)) (w : P→ℝ) := ∑ x∈rows,pathWeight w x

theorem sample_unbiased (rows : Finset (Fin m→P)) (w Δ : P→ℝ) (hΔ : ∀ t,1≤Δ t) :
    avg (law Δ) (sample rows w Δ)=total rows w := by
  unfold sample total
  rw [avg_sum]
  simp_rw [avg_scale,expected_score Δ hΔ,mul_one]

theorem sample_raw_second (rows : Finset (Fin m→P)) (w Δ : P→ℝ) (hΔ : ∀ t,1≤Δ t) :
    avg (law Δ) (fun z => sample rows w Δ z*sample rows w Δ z)=
      ∑ x∈rows,∑ y∈rows,∏ j,pairK w Δ (x j) (y j) := by
  have eq (z : Pick m P) : sample rows w Δ z*sample rows w Δ z =
      ∑ x∈rows,∑ y∈rows,(pathWeight w x*pathWeight w y)*(score Δ x z*score Δ y z) := by
    simp only [sample,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro x _
    apply Finset.sum_congr rfl;intro y _;ring
  simp_rw [eq]
  rw [avg_sum]
  apply Finset.sum_congr rfl;intro x _
  rw [avg_sum]
  apply Finset.sum_congr rfl;intro y _
  rw [avg_scale,expected_pair Δ hΔ]
  simp only [pathWeight,pairK,Finset.prod_mul_distrib]

theorem true_variance_bound (rows : Finset (Fin m→P)) (w Δ : P→ℝ)
    (hw : ∀ t,0≤w t) (hΔ : ∀ t,1≤Δ t) :
    avg (law Δ) (fun z => (sample rows w Δ z-total rows w)^2) ≤
        ((W w)^2+V w Δ)^m-((W w)^2)^m := by
  have sq : (total rows w)^2=∑ x∈rows,∑ y∈rows,∏ j,w (x j)*w (y j) := by
    simp only [total,pow_two,Finset.sum_mul,Finset.mul_sum,pathWeight,Finset.prod_mul_distrib]
    apply Finset.sum_congr rfl;intro x _
    apply Finset.sum_congr rfl;intro y _
    exact mul_comm _ _
  rw [center _ _ (probability_law Δ hΔ).2 _ (sample_unbiased rows w Δ hΔ),sample_raw_second rows w Δ hΔ,sq]
  simpa only [Finset.sum_sub_distrib] using row_covariance_bound rows w Δ hw hΔ
end
end JacobsthalQueue.Sampling
