import DotJac20261227.Eq1908PrimeCells
import DotJac20261227.Eq1916BinTransfer

namespace DotJac20261227.Eq1908SelectedCells
open Filter Finset Set
open scoped Topology BigOperators
open OAI.Erdos970
open ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
open Eq1916BinTransfer Eq1908PrimeCells
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

def actualBin (w a b : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊w^b⌋₊).filter (fun p => intervalGuard false true a b (primeExponent w p))

theorem actualBin_mass (w a b : ℝ) :
    (∑ p ∈ actualBin w a b, 1/(p:ℝ)) = harmonicMass w false true a b := by
  classical
  simp only [actualBin,harmonicMass,Finset.sum_filter,one_div]

theorem actualBin_disjoint {w a b c d : ℝ} (h : b≤c ∨ d≤a) :
    Disjoint (actualBin w a b) (actualBin w c d) := by
  classical
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have hi := (Finset.mem_filter.mp hp).2
  have hj := (Finset.mem_filter.mp hq).2
  change a < primeExponent w p ∧ primeExponent w p ≤ b at hi
  change c < primeExponent w p ∧ primeExponent w p ≤ d at hj
  rcases h with h|h <;> linarith [hi.1,hi.2,hj.1,hj.2]

/-- If the boxes are in decreasing label order, each actual tuple consists of
strictly decreasing, in particular pairwise distinct, genuine primes. -/
theorem tuple_prime_strictAnti {n : ℕ} {w : ℝ} (hw : 1<w) (a b : Fin n → ℝ)
    (hord : ∀ i j : Fin n, i<j → b j≤a i)
    {f : Fin n → ℕ} (hf : f ∈ atoms (fun i => actualBin w (a i) (b i))) :
    (∀ i, (f i).Prime) ∧ StrictAnti f := by
  have existsCell (i : Fin n) := Fintype.mem_piFinset.mp hf i
  have hp (i : Fin n) : (f i).Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp (existsCell i)).1).2
  refine ⟨hp,?_⟩
  intro i j hij
  have h1 := (Finset.mem_filter.mp (existsCell i)).2
  have h2 := (Finset.mem_filter.mp (existsCell j)).2
  change a i < primeExponent w (f i) ∧ primeExponent w (f i) ≤ b i at h1
  change a j < primeExponent w (f j) ∧ primeExponent w (f j) ≤ b j at h2
  by_contra! hle
  have hni : 0 < (f i:ℝ) := by exact_mod_cast (hp i).pos
  have hr : (f i:ℝ) ≤ (f j:ℝ) := by exact_mod_cast hle
  have he : primeExponent w (f i) ≤ primeExponent w (f j) :=
    div_le_div_of_nonneg_right (Real.log_le_log hni hr) (Real.log_pos hw).le
  linarith [h1.1,h2.2,hord i j hij]

/-- For a selected family of disjoint prime-cell label vectors of one fixed
length n, on the manuscript mesh, the original sum over all prime tuples
is bounded by the product Lebesgue-harmonic cell volumes, uniformly in the
number of selected boxes. The precision A is arbitrary and no prime number
theory is left as a hypothesis. -/
theorem actual_boxes_relative {δ A : ℝ} (hδ : 0<δ) (hA : 0≤A) :
    ∀ᶠ w : ℝ in atTop, ∀ n : ℕ, ∀ {ι : Type} [DecidableEq ι] (L : Finset ι)
      (a b : ι → Fin n → ℝ),
    (∀ u∈L, ∀ i, w^δ≤a u i ∧ a u i≤b u i ∧
        w^(-20:ℝ)/2 ≤ (b u i-a u i)*Real.log w ∧ b u i*Real.log w ≤ w) →
    (∀ u∈L, ∀ v∈L, u≠v → ∃ j, b u j≤a v j ∨ b v j≤a u j) →
    (∑ f ∈ L.biUnion (fun u => atoms (fun i => actualBin w (a u i) (b u i))),
        1/((∏ i, f i : ℕ):ℝ)) ≤
      (1+w^(-A))^n * ∑ u∈L, ∏ i, (Real.log (b u i)-Real.log (a u i)) := by
  filter_upwards [actual_cell_relative hδ hA,eventually_ge_atTop (2:ℝ)] with w hcell hw
  intro n ι inst L a b hgrid hsep
  apply selected_mass_le
  · intro u hu v hv huv
    obtain ⟨j,hj⟩ := hsep u hu v hv huv
    exact ⟨j,actualBin_disjoint hj⟩
  · exact (Real.rpow_pos_of_pos (by linarith : 0<w) _).le
  · intro u hu i
    obtain ⟨ha,hab,_,_⟩ := hgrid u hu i
    have ha0 := (Real.rpow_pos_of_pos (by linarith : 0<w) δ).trans_le ha
    exact sub_nonneg.mpr (Real.log_le_log ha0 hab)
  · intro u hu i
    obtain ⟨ha,hab,hh,he⟩ := hgrid u hu i
    rw [actualBin_mass]
    have he' := (abs_le.mp (hcell _ _ ha hab hh he)).2
    linarith

/-- In particular the number of label sequences never multiplies the relative
error, and the total relative factor is at most exp(101/w) for the original
ceil(100 log w) horizon when the single-cell exponent is 2. -/
theorem original_horizon_factor {w : ℝ} (hw : 2≤w) {n : ℕ}
    (hn : n≤⌈100*Real.log w⌉₊) : (1+w^(-(2:ℝ)))^n ≤ Real.exp (101/w) := by
  have hw1 : 1<w := by linarith
  have hpos : 0<w := by linarith
  have hlog := Real.log_pos hw1
  have hceil := Nat.ceil_lt_add_one (show 0≤100*Real.log w by positivity)
  have hloglt := Real.log_le_sub_one_of_pos hpos
  have hN : (n:ℝ)≤101*w := by
    have hn' : (n:ℝ)≤(⌈100*Real.log w⌉₊ : ℝ) := by exact_mod_cast hn
    linarith
  have hnneg : 0≤w^(-(2:ℝ)) := (Real.rpow_pos_of_pos hpos _).le
  calc
    (1+w^(-(2:ℝ)))^n ≤ (Real.exp (w^(-(2:ℝ))))^n := by
      apply pow_le_pow_left₀ (by positivity)
      linarith [Real.add_one_le_exp (w^(-(2:ℝ)))]
    _ = Real.exp ((n:ℝ)*w^(-(2:ℝ))) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp (101/w) := by
      apply Real.exp_le_exp.mpr
      refine (mul_le_mul_of_nonneg_right hN hnneg).trans ?_
      rw [Real.rpow_neg hpos.le,Real.rpow_two]
      apply le_of_eq
      field_simp

end
end DotJac20261227.Eq1908SelectedCells
