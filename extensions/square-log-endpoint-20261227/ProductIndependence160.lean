import ColumnJointMoments160
import Mathlib
open Finset
open scoped BigOperators
namespace JacobsthalQueue.ProductIndependence160
open ColumnJointMoments
noncomputable section
variable {P : Type*} [Fintype P] [DecidableEq P]
variable {q : P→ℕ}

def depends (I : Finset P) (f : (∀ p,Fin (q p))→ℝ) : Prop :=
  ∀ ω η, (∀ p ∈ I, ω p=η p) → f ω=f η

def mix (I : Finset P) (ω η : ∀ p,Fin (q p)) : ∀ p,Fin (q p) :=
  fun p => if p∈I then η p else ω p

def swap (I : Finset P) (x : (∀ p,Fin (q p)) × (∀ p,Fin (q p))) :=
  (mix I x.1 x.2,mix I x.2 x.1)

omit [Fintype P] in
theorem swap_involutive (I : Finset P) : Function.Involutive (swap (q := q) I) := by
  intro x
  apply Prod.ext <;> funext p <;> by_cases hp : p∈I <;> simp [swap,mix,hp]

theorem mix_mem (A : ∀ p,Finset (Fin (q p))) (I : Finset P) {ω η : ∀ p,Fin (q p)}
    (hω : ω ∈ Fintype.piFinset A) (hη : η ∈ Fintype.piFinset A) : mix I ω η ∈ Fintype.piFinset A := by
  apply Fintype.mem_piFinset.mpr
  intro p
  by_cases hp : p∈I
  · simpa [mix,hp] using Fintype.mem_piFinset.mp hη p
  · simpa [mix,hp] using Fintype.mem_piFinset.mp hω p

/-- Exact independence by coordinate-swapping involution. Residue choices
may be arbitrary nonempty sets; the result is for raw sums so even an empty
product of assignments causes no exception. -/
theorem independent_product (A : ∀ p,Finset (Fin (q p))) (I : Finset P)
    (f g : (∀ p,Fin (q p))→ℝ) (hf : depends I f) (hg : depends (univ \ I) g) :
    ((Fintype.piFinset A).card:ℝ)*(∑ ω ∈ Fintype.piFinset A, f ω*g ω) =
      (∑ ω ∈ Fintype.piFinset A, f ω)*(∑ ω ∈ Fintype.piFinset A, g ω) := by
  classical
  let S := Fintype.piFinset A
  have hswap : ∀ x ∈ S ×ˢ S, swap I x ∈ S ×ˢ S := by
    intro x hx
    exact mem_product.mpr ⟨mix_mem A I (mem_product.mp hx).1 (mem_product.mp hx).2,
      mix_mem A I (mem_product.mp hx).2 (mem_product.mp hx).1⟩
  have eq : (S ×ˢ S).image (swap I) = S ×ˢ S := by
    ext x
    constructor
    · rintro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact hswap y hy
    · intro hx
      exact mem_image.mpr ⟨swap I x,hswap x hx,swap_involutive I x⟩
  have hsum : ∑ x ∈ S ×ˢ S, f x.1*g x.1 = ∑ x ∈ S ×ˢ S, f x.2*g x.1 := by
    calc
      _ = ∑ x ∈ S ×ˢ S, f (swap I x).2 * g (swap I x).1 := by
        apply sum_congr rfl
        intro x _
        have he : f (swap I x).2 = f x.1 := hf _ _ (fun p hp => by simp [swap,mix,hp])
        have hg' : g (swap I x).1 = g x.1 := hg _ _ (fun p hp => by simp [swap,mix,(mem_sdiff.mp hp).2])
        rw [he,hg']
      _ = ∑ x ∈ (S ×ˢ S).image (swap I), f x.2*g x.1 := by rw [sum_image (swap_involutive I).injective.injOn]
      _ = _ := by rw [eq]
  rw [sum_product,sum_product] at hsum
  simp only [sum_const,nsmul_eq_mul,←mul_sum,←sum_mul] at hsum
  exact hsum

theorem centered_sum (A : ∀ p,Finset (Fin (q p))) (f : (∀ p,Fin (q p))→ℝ) (hS : 0 < (Fintype.piFinset A).card) :
    ∑ ω ∈ Fintype.piFinset A, (f ω - (∑ η ∈ Fintype.piFinset A,f η)/((Fintype.piFinset A).card:ℝ)) = 0 := by
  have hS' : ((Fintype.piFinset A).card:ℝ) ≠ 0 := by positivity
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  field_simp
  ring

/-- Exact centered isolated factor cancellation, even when some residues
have already been conditioned to fixed singleton sets. -/
theorem isolated_centered (A : ∀ p,Finset (Fin (q p))) (I : Finset P)
    (f g : (∀ p,Fin (q p))→ℝ) (hf : depends I f) (hg : depends (univ \ I) g)
    (hS : 0 < (Fintype.piFinset A).card) :
    ∑ ω ∈ Fintype.piFinset A, (f ω - (∑ η ∈ Fintype.piFinset A,f η)/((Fintype.piFinset A).card:ℝ))*g ω = 0 := by
  let centered := fun ω => f ω - (∑ η ∈ Fintype.piFinset A,f η)/((Fintype.piFinset A).card:ℝ)
  have hc : depends I centered := fun ω η h => congrArg (fun a => a-_) (hf ω η h)
  have H := independent_product A I centered g hc hg
  rw [show ∑ ω ∈ Fintype.piFinset A,centered ω=0 from centered_sum A f hS,zero_mul] at H
  exact (mul_eq_zero.mp H).resolve_left (by positivity)

/-- The actual column hit count depends only on its own selected residues. -/
theorem hit_depends (S : Finset ℕ) (I : Finset P) :
    depends (q := q) I (fun ω => ((hitPositions S q I ω).card:ℝ)) := by
  intro ω η h
  have he : hitPositions S q I ω=hitPositions S q I η := by
    ext n
    simp only [hitPositions,mem_filter]
    constructor
    · rintro ⟨hn,hp⟩
      exact ⟨hn,fun p hi => (hp p hi).trans (congrArg Fin.val (h p hi))⟩
    · rintro ⟨hn,hp⟩
      exact ⟨hn,fun p hi => (hp p hi).trans (congrArg Fin.val (h p hi).symm)⟩
  exact congrArg (fun F : Finset ℕ => (F.card:ℝ)) he

def weightedColumn (S : Finset ℕ) (I : Finset P) (Δ : ℝ) (ω : ∀ p,Fin (q p)) : ℝ :=
  Δ*((hitPositions S q I ω).card:ℝ)

def centeredColumn (A : ∀ p,Finset (Fin (q p))) (S : Finset ℕ) (I : Finset P) (Δ : ℝ) (ω : ∀ p,Fin (q p)) : ℝ :=
  weightedColumn S I Δ ω - (∑ η ∈ Fintype.piFinset A,weightedColumn S I Δ η)/((Fintype.piFinset A).card:ℝ)

theorem centered_depends (A : ∀ p,Finset (Fin (q p))) (S : Finset ℕ) (I : Finset P) (Δ : ℝ) :
    depends I (centeredColumn A S I Δ) := by
  intro ω η h
  unfold centeredColumn weightedColumn
  have hh : ((hitPositions S q I ω).card:ℝ) = ((hitPositions S q I η).card:ℝ) := hit_depends S I ω η h
  rw [hh]

/-- Exact vanishing term from Section 160.3: one column disjoint from every
other column in the ordered tuple. Arbitrary overlap among other columns
is permitted, and all column variables use actual residue-hit counts. -/
theorem actual_isolated_vertex {m : ℕ} (A : ∀ p,Finset (Fin (q p))) (S : Finset ℕ)
    (I : Fin m → Finset P) (Δ : Fin m→ℝ) (i : Fin m)
    (hisol : ∀ j, j≠i → Disjoint (I i) (I j)) (hS : 0 < (Fintype.piFinset A).card) :
    ∑ ω ∈ Fintype.piFinset A, ∏ j, centeredColumn A S (I j) (Δ j) ω = 0 := by
  let f := weightedColumn (q := q) S (I i) (Δ i)
  let g := fun ω : ∀ p,Fin (q p) => ∏ j ∈ univ.erase i, centeredColumn A S (I j) (Δ j) ω
  have hf : depends (I i) f := fun ω η h => congrArg (fun x => Δ i*x) (hit_depends S (I i) ω η h)
  have hg : depends (univ \ I i) g := by
    intro ω η h
    apply prod_congr rfl
    intro j hj
    apply centered_depends A S (I j) (Δ j) ω η
    intro p hp
    exact h p (mem_sdiff.mpr ⟨mem_univ _,fun hpi => Finset.disjoint_left.mp (hisol j (mem_erase.mp hj).1) hpi hp⟩)
  have H := isolated_centered A (I i) f g hf hg hS
  change ∑ ω ∈ Fintype.piFinset A, centeredColumn A S (I i) (Δ i) ω * g ω = 0 at H
  rw [← H]
  apply sum_congr rfl
  intro ω _
  exact (mul_prod_erase _ _ (mem_univ i)).symm

/-- Completely removing the isolated-vertex terms from the actual centered
moment expansion. The surviving tuples may have arbitrary multiplicities
and overlap graphs; no estimates for their connected components imposed. -/
theorem centered_moment_trim {C : Type*} [DecidableEq C] (m : ℕ)
    (A : ∀ p,Finset (Fin (q p))) (S : Finset ℕ) (F : Finset C) (I : C→Finset P) (Δ : C→ℝ)
    (hS : 0 < (Fintype.piFinset A).card) :
    ∑ ω ∈ Fintype.piFinset A, (∑ c ∈ F, centeredColumn A S (I c) (Δ c) ω)^m =
      ∑ js ∈ (Fintype.piFinset (fun _ : Fin m => F)).filter
        (fun js => ¬ ∃ i : Fin m, ∀ j : Fin m, j≠i → Disjoint (I (js i)) (I (js j))),
        ∑ ω ∈ Fintype.piFinset A, ∏ j : Fin m, centeredColumn A S (I (js j)) (Δ (js j)) ω := by
  classical
  let T := Fintype.piFinset (fun _ : Fin m => F)
  calc
    _ = ∑ ω ∈ Fintype.piFinset A, ∑ js ∈ T, ∏ j : Fin m, centeredColumn A S (I (js j)) (Δ (js j)) ω := by
      apply sum_congr rfl
      intro ω _
      exact Finset.sum_pow' F (fun c => centeredColumn A S (I c) (Δ c) ω) m
    _ = ∑ js ∈ T, ∑ ω ∈ Fintype.piFinset A, ∏ j : Fin m, centeredColumn A S (I (js j)) (Δ (js j)) ω := Finset.sum_comm
    _ = _ := by
      symm
      apply sum_subset (filter_subset _ _)
      intro js hjs hnot
      have hi : ∃ i : Fin m, ∀ j : Fin m, j≠i → Disjoint (I (js i)) (I (js j)) := by
        by_contra hn
        exact hnot (mem_filter.mpr ⟨hjs,hn⟩)
      obtain ⟨i,hi⟩ := hi
      exact actual_isolated_vertex A S (I ∘ js) (Δ ∘ js) i hi hS
end
end JacobsthalQueue.ProductIndependence160



