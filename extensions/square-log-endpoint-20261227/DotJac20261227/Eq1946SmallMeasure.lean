import DotJac20261227.Eq1946SmallBudget
import DotJac20261227.Eq1946SmallPeriod

/-! Actual finite positive measure in §176.4: two-sided relative error
for the true m rows, and exact conditional complete-period T0 law.
The last scalar floor budget is explicit, not an assumed joint probability. -/
namespace DotJac20261227.Eq1946SmallMeasure
open Finset
open DotJac20261227.Eq1946SmallRows DotJac20261227.Eq1946SmallJoint
open DotJac20261227.Eq1946SmallAffine DotJac20261227.Eq1946SmallPeriod
open DotJac20261227.Eq1946SmallRealRows DotJac20261227.Eq1946SmallBudget
open scoped BigOperators Classical
noncomputable section

theorem actual_event_zero (J H : ℕ) (A : ℤ) (B S : Finset ℕ)
    (hS : ∀ t∈S,t.Prime) (beta : ∀t:ℕ,ZMod t) (u h : ∀t:ℕ,(ZMod t)ˣ)
    (j : ℕ→ℤ) (P : Finset ℤ)
    (hz : ∃ t∈S,(P.image (fun j:ℤ=>(j:ZMod t))).card=t) :
    actualEvent J H A B S beta u h j P=∅ := by
  obtain ⟨t,ht,he⟩ := hz
  let _ : NeZero t := ⟨(hS t ht).ne_zero⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨i,hi,hh⟩ := zero_retention (A:ZMod t) (beta t) (u t) (h t) P he n
  exact (mem_filter.mp hn).2.2.2 t ht i hi hh

theorem actual_event_relative (J H : ℕ) (hH : 0<H) (A : ℤ) (B S : Finset ℕ)
    (hB : ∀ t∈B,t.Prime) (hS : ∀ t∈S,t.Prime)
    (hBS : Disjoint B S) (hBH : Disjoint B H.primeFactors)
    (hSH : Disjoint S H.primeFactors)
    (beta : ∀t:ℕ,ZMod t) (u h : ∀t:ℕ,(ZMod t)ˣ)
    (j : ℕ→ℤ) (P : Finset ℤ) (hP : P.card≤2)
    (hzero : ∀ t∈S,(P.image (fun j:ℤ=>(j:ZMod t))).card<t)
    (N : ℕ) (hN : 0<N) (hSN : ∀ t∈S,t≤N)
    (v : ℝ) (hv : 1≤v) (hNv : (N:ℝ)≤Real.exp v)
    (k : ℕ) (hk : ((2*k+1:ℕ):ℝ)*Real.log 2≥2000*v)
    (hfloor : (2:ℝ)^H.primeFactors.card*(N:ℝ)^(2*k+1) ≤
       Real.exp (-2000*v)*((J:ℝ)*(H.totient:ℝ)/((H:ℝ)*(∏ t∈B,(t:ℝ))))) :
    |((actualEvent J H A B S beta u h j P).card:ℝ)-
       ((J:ℝ)*(H.totient:ℝ)/((H:ℝ)*(∏ t∈B,(t:ℝ))))*
         (∏ t∈S,(1-actualDensity P t))| ≤
       Real.exp (-1000*v)*
       (((J:ℝ)*(H.totient:ℝ)/((H:ℝ)*(∏ t∈B,(t:ℝ))))*
         (∏ t∈S,(1-actualDensity P t))) := by
  let Q := ∏ t∈B,t
  let L := (J:ℝ)*(H.totient:ℝ)/((H:ℝ)*Q)
  let F := actualForbidden A beta u h P
  let g := shiftedZero A
  let ε := Real.exp (-2000*v)
  have hQ : 0<Q := prod_pos (fun t ht=>(hB t ht).pos)
  have hL : 0≤L := by dsimp [L]; positivity
  have hF : ∀ t∈S,∀ a∈F t,a<t := by
    intro t ht a ha
    let _ : NeZero t := ⟨(hS t ht).ne_zero⟩
    exact mem_range.mp (forbidden_subset (A:ZMod t) (beta t) (u t) (h t) P ha)
  have hg : ∀ t∈H.primeFactors,g t<t := fun t ht=>
    shiftedZero_lt A t (Nat.pos_of_mem_primeFactors ht)
  have hcS : ∀ t∈S,Q.Coprime t := by
    intro t ht
    apply Nat.coprime_prod_left_iff.mpr
    intro b hb
    exact (hB b hb).coprime_iff_not_dvd.mpr (fun hd=>
      (Finset.disjoint_left.mp hBS hb) ((Nat.prime_dvd_prime_iff_eq (hB b hb) (hS t ht)).mp hd ▸ ht))
  have hcH : Q.Coprime H := by
    apply Nat.coprime_prod_left_iff.mpr
    intro b hb
    exact (hB b hb).coprime_iff_not_dvd.mpr (fun hd=>
      (Finset.disjoint_left.mp hBH hb) ((hB b hb).mem_primeFactors hd hH.ne'))
  have hfloor' : (2:ℝ)^H.primeFactors.card*(N:ℝ)^(2*k+1)≤ε*L := by
    dsimp [ε,L,Q]
    push_cast
    exact hfloor
  have hrow := floor_budget S F hS (N:ℝ) (by exact_mod_cast hN)
      (fun t ht=>by exact_mod_cast hSN t ht) k ((2:ℝ)^H.primeFactors.card)
      L ε (by positivity) hfloor'
  obtain ⟨r,hr⟩ := actual_event_mass J H hH A B S hB hS beta u h j P
  have hsieve := actual_joint_sieve J Q r H hH hQ S F g hS hF hg hSH hcS hcH ε 2
    (Real.exp_nonneg _) (by norm_num) k hrow
  have hbound :
      |((actualEvent J H A B S beta u h j P).card:ℝ)-L*(∏ t∈S,(1-density F t))| ≤
      ε*L*(∏ t∈S,(1+density F t))+
        L*Real.exp (2*(∑ t∈S,density F t))/2^(2*k+1) := by
    rw [hr]
    exact hsieve
  have hb t ht : density F t=actualDensity P t := density_identity A beta u h P t (hS t ht)
  have he1 : (∏ t∈S,(1-density F t))=∏ t∈S,(1-actualDensity P t) := by
    exact prod_congr rfl (fun t ht=>by rw [hb t ht])
  have he2 : (∏ t∈S,(1+density F t))=∏ t∈S,(1+actualDensity P t) := by
    exact prod_congr rfl (fun t ht=>by rw [hb t ht])
  have he3 : (∑ t∈S,density F t)=∑ t∈S,actualDensity P t := sum_congr rfl hb
  rw [he1,he2,he3] at hbound
  have hbudget := relative_budget S (actualDensity P)
    (fun t ht=>⟨density_nonneg P t,density_le_two_thirds P hP t (hS t ht) (hzero t ht)⟩)
    v hv (total_density_bound S P hP hS N hN hSN v hNv) k hk
  have hres := hbound.trans (show
      ε*L*(∏ t∈S,(1+actualDensity P t))+
        L*Real.exp (2*(∑ t∈S,actualDensity P t))/2^(2*k+1) ≤
        Real.exp (-1000*v)*(L*(∏ t∈S,(1-actualDensity P t))) from calc
      _ = L*(ε*(∏ t∈S,(1+actualDensity P t))+
        Real.exp (2*(∑ t∈S,actualDensity P t))/2^(2*k+1)) := by ring
      _ ≤ L*(Real.exp (-1000*v)*(∏ t∈S,(1-actualDensity P t))) :=
        mul_le_mul_of_nonneg_left hbudget hL
      _ = _ := by ring)
  dsimp [L,Q] at hres
  push_cast at hres
  exact hres

/-- Conditional T0 sample factor. The actual permitted local class sets
may depend arbitrarily on the chosen m and p, provided their sizes are
the (now proven) fixed affine cardinalities. Every conditional factor is
derived from the complete integer period, not supplied as a probability. -/
theorem exact_conditional_factor {Ω : Type*} [DecidableEq Ω]
    (U : Finset Ω) (T0 : Finset ℕ) (hT : ∀ t∈T0,t.Prime)
    (F : Ω→ℕ→Finset ℕ) (c : ℕ→ℕ) (μ : Ω→ℝ)
    (hF : ∀ a∈U,∀ t∈T0,∀ x∈F a t,x<t)
    (hc : ∀ a∈U,∀ t∈T0,(F a t).card=c t) :
    (∑ a∈U, μ a*
       (((rows (∏ t∈T0,t) 1 0 T0 (F a)).card:ℝ)/(∏ t∈T0,(t:ℝ)))) =
       (∑ a∈U,μ a)*(∏ t∈T0,(c t:ℝ)/t) := by
  rw [sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [uniform_period T0 (F a) hT (hF a ha)]
  congr 1
  apply prod_congr rfl
  intro t ht
  unfold density
  rw [hc a ha t ht]

/-- Averaging true non-independent conditional measures over all uniform
unit choices cannot enlarge relative error. -/
theorem uniform_average_relative {Ω : Type*} [DecidableEq Ω]
    (U : Finset Ω) (hU : U.Nonempty) (f : Ω→ℝ) (M ε : ℝ)
    (hf : ∀ a∈U,|f a-M|≤ε*M) :
    |(∑ a∈U,f a)/(U.card:ℝ)-M|≤ε*M := by
  have hcard : 0<(U.card:ℝ) := by exact_mod_cast card_pos.mpr hU
  have he : (∑ a∈U,f a)/(U.card:ℝ)-M =
      (∑ a∈U,(f a-M))/(U.card:ℝ) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    field_simp
  rw [he,abs_div,abs_of_pos hcard]
  apply (div_le_iff₀ hcard).mpr
  calc
    _ ≤ ∑ a∈U,|f a-M| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a∈U,ε*M := sum_le_sum hf
    _ = _ := by simp [nsmul_eq_mul]; ring

end
end DotJac20261227.Eq1946SmallMeasure
