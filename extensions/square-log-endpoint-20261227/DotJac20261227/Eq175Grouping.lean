import DotJac20261227.Eq175PatternSum

/-! True (1931) layer weight bound for independent per-layer budgets, on
any finite set of ordered columns, not just on an idealized iid list. -/
open Finset
open scoped BigOperators
namespace DotJac20261227.Eq175Grouping
noncomputable section
open DotJac20261227.Eq175PatternSum

theorem monotone_code {m G : ℕ} (f : Fin m→Fin G) (hf : Monotone f) :
    StrictMono (fun i : Fin m => (i:ℕ)+(f i:ℕ)) := by
  intro i j hij
  have h := hf hij.le
  exact Nat.add_lt_add_of_lt_of_le hij h

def groupCode {m G : ℕ} (f : Fin m→Fin G) : Finset ℕ :=
  univ.image (fun i=>i.val+(f i).val)

theorem groupCode_inj {m G : ℕ} (f g : Fin m→Fin G) (hf : Monotone f) (hg : Monotone g)
    (he : groupCode f=groupCode g) : f=g := by
  funext i
  apply Fin.ext
  have h := monotone_image_unique (univ : Finset (Fin m))
    (fun i=>i.val+(f i).val) (fun i=>i.val+(g i).val)
    ((monotone_code f hf).strictMonoOn _) ((monotone_code g hg).strictMonoOn _) he i (mem_univ _)
  omega

theorem nondecreasing_count {m G : ℕ} (Q : Finset (Fin m→Fin G))
    (hQ : ∀f∈Q,Monotone f) : Q.card≤2^(m+G) := by
  rw [← card_range (m+G),← card_powerset]
  apply card_le_card_of_injOn groupCode
  · intro f hf
    apply mem_powerset.mpr
    intro i hi
    obtain ⟨j,_,rfl⟩:=mem_image.mp hi
    exact mem_range.mpr (by omega)
  · intro f hf g hg he
    exact groupCode_inj f g (hQ f hf) (hQ g hg) he

theorem layer_groups {m G : ℕ} {P : Type*} [LinearOrder P]
    (F : Finset (Fin m→P)) (A : Fin m→Finset P) (τ : P→ℝ)
    (g : P→Fin G) (B : ℝ) (hB : 0≤B) (hτ : ∀p,0≤τ p)
    (hg : Monotone g) (hF : ∀f∈F,StrictMono f ∧ ∀i,f i∈A i)
    (hgood : ∀i b,∑p∈(A i).filter (fun p=>g p=b),τ p≤B) :
    ∑f∈F,∏i,τ (f i)≤ B^m * (2:ℝ)^(m+G) := by
  classical
  let r := fun f : Fin m→P => g∘f
  let Q := F.image r
  have hmaps : ∀f∈F,r f∈Q := fun f hf=>mem_image_of_mem r hf
  have hcnt := nondecreasing_count Q (fun r hr=>by
    obtain ⟨f,hf,rfl⟩:=mem_image.mp hr
    exact hg.comp (hF f hf).1.monotone)
  have hfib (c : Fin m→Fin G) :
      ∑f∈F.filter (fun f=>r f=c),∏i,τ (f i)≤B^m := by
    let T := fun i : Fin m => (A i).filter (fun p=>g p=c i)
    have hsub : F.filter (fun f=>r f=c) ⊆ Fintype.piFinset T := by
      intro f hf
      obtain ⟨hf,he⟩:=mem_filter.mp hf
      apply Fintype.mem_piFinset.mpr
      intro i
      exact mem_filter.mpr ⟨(hF f hf).2 i,congrFun he i⟩
    calc
      _ ≤ ∑f∈Fintype.piFinset T,∏i,τ (f i) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun f _ _=>prod_nonneg (fun i _=>hτ (f i)))
      _ = ∏i,∑p∈T i,τ p := (prod_univ_sum T (fun _ p=>τ p)).symm
      _ ≤ B^m := by
        refine (prod_le_prod₀ (fun i _=>sum_nonneg (fun p _=>hτ p))
          (fun i _=>hgood i (c i))).trans_eq ?_
        simp
  calc
    _ = ∑c∈Q,∑f∈F.filter (fun f=>r f=c),∏i,τ (f i) :=
      (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑_c∈Q,B^m := sum_le_sum (fun c _=>hfib c)
    _ = B^m*(Q.card:ℝ) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hcnt) (pow_nonneg hB _)


/-- Arbitrary ordered sublayers are covered, not just an initial segment.
Reindexing uses the canonical order-isomorphism of the remaining finite
linear order. This is exactly what each projected overlap fiber needs. -/
theorem arbitrary_ordered_groups {L P : Type*} [Fintype L] [LinearOrder L] [LinearOrder P]
    {G : ℕ} (F : Finset (L→P)) (A : L→Finset P) (τ : P→ℝ)
    (g : P→Fin G) (B : ℝ) (hB : 0≤B) (hτ : ∀p,0≤τ p)
    (hg : Monotone g) (hF : ∀f∈F,StrictMono f ∧ ∀i,f i∈A i)
    (hgood : ∀i b,∑p∈(A i).filter (fun p=>g p=b),τ p≤B) :
    ∑f∈F,∏i,τ (f i) ≤ B^(Fintype.card L)*(2:ℝ)^((Fintype.card L)+G) := by
  classical
  let e := Fintype.orderIsoFinOfCardEq L rfl
  let φ := fun f : L→P => f∘e
  have hinj : Function.Injective φ := by
    intro f g he
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun he j
  have hp (f : L→P) : ∏i:L,τ (f i)=∏j:Fin (Fintype.card L),τ (φ f j) := by
    symm
    apply Fintype.prod_equiv e.toEquiv
    intro j
    rfl
  have hsum : ∑f∈F,∏i,τ (f i) = ∑r∈F.image φ,∏j,τ (r j) := by
    rw [sum_image hinj.injOn]
    apply sum_congr rfl
    intro f _
    exact hp f
  rw [hsum]
  apply layer_groups (F.image φ) (fun i=>A (e i)) τ g B hB hτ hg ?_ (fun i=>hgood (e i))
  intro r hr
  obtain ⟨f,hf,rfl⟩:=mem_image.mp hr
  exact ⟨(hF f hf).1.comp e.strictMono,fun j=>(hF f hf).2 (e j)⟩


/-- Actual unseen subcolumns formed by deleting an arbitrary fixed subset
of old-prime positions inherit the source layer/group qualification. The
sum is bounded by the same original-layer budget, even if positions are not
contiguous and are chosen by the exact overlap event. -/
theorem projected_groups {m G : ℕ} {P : Type*} [LinearOrder P]
    (F : Finset (Fin m→P)) (A : Fin m→Finset P) (τ : P→ℝ)
    (g : P→Fin G) (B : ℝ) (hB : 1≤B) (hτ : ∀p,0≤τ p)
    (hg : Monotone g) (hF : ∀f∈F,StrictMono f ∧ ∀i,f i∈A i)
    (hgood : ∀i b,∑p∈(A i).filter (fun p=>g p=b),τ p≤B)
    (U V : Finset P) (T : Finset (Fin m)) :
    ∑r∈(fibre F U V T).image (projectFree T),∏i,τ (r i) ≤
      B^m*(2:ℝ)^(m+G) := by
  classical
  let Q := (fibre F U V T).image (projectFree T)
  have hf : ∀r∈Q,StrictMono r ∧ ∀i : {i // i∉T}, r i∈A i.1 := by
    intro r hr
    obtain ⟨f,hf,rfl⟩:=mem_image.mp hr
    exact ⟨fun i j hij=>(hF f (mem_filter.mp hf).1).1 hij,
      fun i=>(hF f (mem_filter.mp hf).1).2 i.1⟩
  apply (arbitrary_ordered_groups Q (fun i : {i // i∉T}=>A i.1) τ g B (by linarith)
      hτ hg hf (fun i=>hgood i.1)).trans
  have hc : Fintype.card {i : Fin m // i∉T} ≤ m := by simp
  exact mul_le_mul (pow_le_pow_right₀ hB hc)
    (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hc G)) (by positivity) (by positivity)


end
end DotJac20261227.Eq175Grouping
#print axioms DotJac20261227.Eq175Grouping.nondecreasing_count
#print axioms DotJac20261227.Eq175Grouping.layer_groups
#print axioms DotJac20261227.Eq175Grouping.arbitrary_ordered_groups
#print axioms DotJac20261227.Eq175Grouping.projected_groups