import DotJac20261227.DayThinActualFamily231
import DotJac20261227.DayThinObservables231
import DotJac20261227.DayThinQualification231
import DotJac20261227.DayBernoulli231

open Finset Real
open scoped BigOperators
namespace DotJac20261227.DayActualExpectedTerminal231
open DotJac20261227.DayThinRates230 DotJac20261227.DayThinActualRetention230
open DotJac20261227.DayThinActualFamily231 DotJac20261227.DayThinObservables231
open DotJac20261227.DayThinTestingLeaves230 DotJac20261227.DayThinBetaWalkFields230
open DotJac20261227.DayThinQualification231
open DotJac20261227.DayBernoulli231
noncomputable section
open Classical
set_option maxHeartbeats 1000000

/-- The actual column uses a different layer coordinate for each list index. -/
def terminalColumn (w : ℝ) (n : ℕ) (hn : n ≤ height w) (I : List ℕ) :
    Finset (Fin (height w) × ℕ) :=
  (univ : Finset (Fin n)).image
    (fun j => (⟨j.val,j.isLt.trans_le hn⟩,pick I j.val))

theorem column_subset_choices {w δ R lam : ℝ} {e₀ : Bool} {n : ℕ}
    (hn : n ≤ height w) {I : List ℕ} (hI : I ∈ terminalAt w δ R lam e₀ n) :
    terminalColumn w n hn I ⊆ choices w δ := by
  obtain ⟨hlen,r,b,C,e,path,_⟩ := terminalAt_iff.mp hI
  have hprime := (walk_index_fields path).1
  intro a ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp ha
  exact mem_product.mpr ⟨mem_univ _,hprime j.val (hlen.symm ▸ j.isLt)⟩

/-- The literal layer-by-layer picked predicate is exactly containment
of the whole selected column; no independent artificial index population. -/
theorem picked_iff_column {w δ R lam : ℝ} {e₀ : Bool} {n : ℕ}
    (hn : n ≤ height w) {I : List ℕ} (hI : I ∈ terminalAt w δ R lam e₀ n)
    (S : Selection w) :
    picked w (layerSample w δ S) I ↔ terminalColumn w n hn I ⊆ S := by
  obtain ⟨hlen,r,b,C,e,path,_⟩ := terminalAt_iff.mp hI
  have hprime := (walk_index_fields path).1
  constructor
  · intro h a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp (h ⟨j.val,j.isLt.trans_le hn⟩ (hlen.symm ▸ j.isLt))).2
  · intro h i hi
    let j : Fin n := ⟨i.val,hlen ▸ hi⟩
    have hj : (i,pick I i.val) ∈ terminalColumn w n hn I := by
      refine mem_image.mpr ⟨j,mem_univ _,?_⟩
      apply Prod.ext
      · exact Fin.ext rfl
      · rfl
    exact mem_filter.mpr ⟨hprime i.val hi,h hj⟩

/-- Product over the real selected layer-prime column is the product
over the original prime set. All different indices really have
different primes, proved from the actual descending walk. -/
theorem column_delta_product {w δ R lam : ℝ} {e₀ : Bool} {n : ℕ}
    (hn : n ≤ height w) {I : List ℕ} (hI : I ∈ terminalAt w δ R lam e₀ n) :
    (∏ a ∈ terminalColumn w n hn I,Δ w a.2) = ΔWeight w I := by
  obtain ⟨hlen,r,b,C,e,path,_⟩ := terminalAt_iff.mp hI
  have hord := (walk_index_fields path).2.1
  have hinj : Function.Injective (fun j : Fin n => pick I j.val) := by
    intro i j hij
    apply Fin.ext
    by_contra hneq
    rcases lt_or_gt_of_ne hneq with hij' | hij'
    · exact (ne_of_lt (hord i.val j.val hij' (hlen.symm ▸ j.isLt))) hij.symm
    · exact (ne_of_lt (hord j.val i.val hij' (hlen.symm ▸ i.isLt))) hij
  have himage : (univ : Finset (Fin n)).image (fun j => pick I j.val) = I.toFinset := by
    ext p
    constructor
    · intro hp
      obtain ⟨j,_,rfl⟩ := mem_image.mp hp
      rw [List.mem_toFinset,pick_valid (hlen.symm ▸ j.isLt)]
      exact List.getElem_mem (hlen.symm ▸ j.isLt)
    · intro hp
      obtain ⟨j,hj,hp⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hp)
      refine mem_image.mpr ⟨⟨j,hlen ▸ hj⟩,mem_univ _,?_⟩
      simpa only [pick_valid hj] using hp
  have hcol : (∏ a ∈ terminalColumn w n hn I,Δ w a.2)
      = ∏ j : Fin n,Δ w (pick I j.val) := by
    unfold terminalColumn
    rw [Finset.prod_image]
    intro a _ b _ he
    exact Fin.ext (congrArg (fun x : Fin (height w) × ℕ => x.1.val) he)
  rw [hcol,ΔWeight,← himage,Finset.prod_image]
  intro a _ b _ he
  exact hinj he

theorem actual_delta_positive {w δ : ℝ} (hw : 0 < w) {p : ℕ} (hp : p ∈ testP w δ) :
    0 < Δ w p := by
  unfold Δ
  exact div_pos (by exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.pos)
    (Real.rpow_pos_of_pos hw _)

/-- Exact terminal expectation (1938) at each actual depth. The law is
the source independent Bernoulli law over all genuine choices, and
all terminal lists are actual truncated walks. -/
theorem expected_terminal_sPrime (w δ R lam : ℝ) (e₀ : Bool)
    {n : ℕ} (hn : n ≤ height w) (hw : 0 < w) :
    (∑ S ∈ (choices w δ).powerset,
      weight (choices w δ) (selectionRate w) S *
        sPrime w (LAt w δ R lam e₀ (layerSample w δ S) n))
      = ∑ I ∈ terminalAt w δ R lam e₀ n,pathWeight I := by
  let F := terminalAt w δ R lam e₀ n
  let col := terminalColumn w n hn
  have hcol : ∀I∈ F,col I⊆ choices w δ :=
    fun I hI => column_subset_choices hn hI
  have hΔ : ∀a∈ choices w δ,0< Δ w a.2 :=
    fun a ha => actual_delta_positive hw (mem_product.mp ha).2
  have hfamily (S : Finset (Fin (height w) × ℕ)) :
      LAt w δ R lam e₀ (layerSample w δ S) n = F.filter (fun I => col I⊆ S) := by
    ext I
    rw [LAt,mem_filter,mem_filter]
    constructor
    · rintro ⟨hI,hpick⟩
      exact ⟨hI,(picked_iff_column hn hI S).mp hpick⟩
    · rintro ⟨hI,hS⟩
      exact ⟨hI,(picked_iff_column hn hI S).mpr hS⟩
  have hterm (S : Finset (Fin (height w) × ℕ)) :
      sPrime w (LAt w δ R lam e₀ (layerSample w δ S) n)
        = ∑ I∈ F.filter (fun I=> col I⊆ S),(∏ a∈ col I,Δ w a.2)*pathWeight I := by
    rw [hfamily S,sPrime]
    apply sum_congr rfl
    intro I hI
    rw [column_delta_product hn (mem_filter.mp hI).1]
  calc
    _ = ∑ S∈(choices w δ).powerset,weight (choices w δ) (selectionRate w) S *
        (∑ I∈F.filter (fun I => col I⊆S),(∏ a∈col I,Δ w a.2)*pathWeight I) := by
      apply sum_congr rfl
      intro S _
      exact congrArg (fun q => weight (choices w δ) (selectionRate w) S*q)
        (hterm S)
    _ = _ := expected_columns (choices w δ) F col (fun a => Δ w a.2) pathWeight hcol hΔ

/-- Sum of the exact terminal expectations across all actual depths,
including the mandatory maximum-height leaves. -/
theorem expected_terminal_total (w δ R lam : ℝ) (e₀ : Bool) (hw : 0< w) :
    (∑ S ∈ (choices w δ).powerset,weight (choices w δ) (selectionRate w) S *
      ∑ n∈ range (height w+1),sPrime w (LAt w δ R lam e₀ (layerSample w δ S) n))
      = ∑ n∈ range (height w+1),∑ I∈ terminalAt w δ R lam e₀ n,pathWeight I := by
  calc
    _ = ∑ S ∈ (choices w δ).powerset, ∑ n∈range (height w+1),
        weight (choices w δ) (selectionRate w) S *
          sPrime w (LAt w δ R lam e₀ (layerSample w δ S) n) := by
      apply sum_congr rfl
      intro S _
      rw [mul_sum]
    _ = ∑ n∈range (height w+1), ∑ S ∈ (choices w δ).powerset,
        weight (choices w δ) (selectionRate w) S *
          sPrime w (LAt w δ R lam e₀ (layerSample w δ S) n) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro n hn
      exact expected_terminal_sPrime w δ R lam e₀ (Nat.lt_succ_iff.mp (mem_range.mp hn)) hw

end
end DotJac20261227.DayActualExpectedTerminal231
