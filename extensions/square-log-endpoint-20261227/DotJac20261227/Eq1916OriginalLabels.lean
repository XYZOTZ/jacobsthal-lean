import DotJac20261227.Eq1908OriginalGrid
import DotJac20261227.Eq1908SelectedCells
import DotJac20261227.Eq1916LabelFlow

namespace DotJac20261227.Eq1916OriginalLabels
open Set Finset Filter
open scoped BigOperators Topology
open Eq1908OriginalGrid Eq1908SelectedCells Eq1916LabelFlow Eq1916BinTransfer
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

abbrev Word (w D : ℝ) (n : ℕ) := Fin n → Fin (segments w D)
def before (n j:ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => i.val<j)
def parityAt (e:Bool) (j:ℕ) : Bool := if Even j then e else !e
def repr {w D:ℝ} {n:ℕ} (u:Word w D n) (j:Fin n) : ℝ := lower w D (u j)
def discrete {w D:ℝ} {n:ℕ} (u:Word w D n) (root Γ:ℝ) (k:ℕ) : ℝ :=
  labelRadius (before n k) root Γ (repr u)

/-- Exactly the distinct-bin, fixed-length, terminal missed-mark label selector.
Parity is the actual parity *before* a step in the retention rule and *after*
a step in (1915). The same concrete residual radius is used throughout. -/
def missedLabels (w D root Γ K lo hi:ℝ) (e:Bool) (n:ℕ) : Finset (Word w D n) :=
  Finset.univ.filter (fun u =>
    StrictAnti u ∧
    (∀ j:Fin n, parityAt e j.val=false → 3*repr u j-Γ/2 ≤ discrete u root Γ j.val) ∧
    discrete u root Γ n ≤ K ∧
    ∀ j:Fin n, ¬(parityAt e (j.val+1)=true ∧ lo ≤ repr u j ∧ repr u j ≤ hi ∧
      206/100 ≤ discrete u root Γ (j.val+1)/repr u j ∧
      discrete u root Γ (j.val+1)/repr u j ≤ 216/100))

def primeTuples (w D root Γ K lo hi:ℝ) (e:Bool) (n:ℕ) : Finset (Fin n → ℕ) :=
  (missedLabels w D root Γ K lo hi e n).biUnion
    (fun u => atoms (fun j => actualBin w (repr u j) (upper w D (u j))))

def actualProducts (w D root Γ K lo hi:ℝ) (e:Bool) (n:ℕ) : Finset ℕ :=
  (primeTuples w D root Γ K lo hi e n).image (fun f => ∏ i, f i)

theorem tuple_valid {w D root Γ K lo hi:ℝ} (hw:1<w) (hg:w^(-20:ℝ) ≤ w-D*Real.log w)
    {e:Bool} {n:ℕ} {f : Fin n → ℕ} (hf:f ∈ primeTuples w D root Γ K lo hi e n) :
    (∀ i,(f i).Prime) ∧ StrictAnti f := by
  obtain ⟨u,hu,hf⟩ := Finset.mem_biUnion.mp hf
  have hu' := (Finset.mem_filter.mp hu).2.1
  exact tuple_prime_strictAnti hw (repr u) (fun i => upper w D (u i))
    (fun i j hij => separated hw hg (hu' hij)) hf

theorem labels_separated {w D:ℝ} (hw:1<w) (hg:w^(-20:ℝ) ≤ w-D*Real.log w)
    {n:ℕ} {u v : Word w D n} (hne:u ≠ v) :
    ∃j, upper w D (u j) ≤ repr v j ∨ upper w D (v j) ≤ repr u j := by
  classical
  have hx : ∃j,u j ≠ v j := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨j,hj⟩:=hx
  rcases lt_or_gt_of_ne hj with h|h
  · exact ⟨j,Or.inl (separated hw hg h)⟩
  · exact ⟨j,Or.inr (separated hw hg h)⟩

/-- The original finite *denominator* sum for the fully specified missed
paths is bounded by the disjoint harmonic boxes, not an unweighted hit
probability. No prime distribution or combinatorial coverage premise. -/
theorem actual_missed_mass {δ:ℝ} (hδ:0<δ) (hδ1:δ<1) :
    ∀ᶠ w:ℝ in atTop, ∀ (root K lo hi:ℝ) (e:Bool) (n:ℕ), n ≤ ⌈100*Real.log w⌉₊ → (∑ d ∈ actualProducts w (w^δ) root (w^(-10:ℝ)) K lo hi e n, (1/(d:ℝ))) ≤ Real.exp (101/w) * ∑ u ∈ missedLabels w (w^δ) root (w^(-10:ℝ)) K lo hi e n,
      ∏ j, (Real.log (upper w (w^δ) (u j))-Real.log (repr u j)) := by
  filter_upwards [actual_boxes_relative hδ (A:=2) (by norm_num),gap_eventually hδ1,
    eventually_ge_atTop (2:ℝ)] with w hrel hg hw2
  intro root K lo hi e n hn
  have hw:1<w:=by linarith
  let D:=w^δ
  let Γ:=w^(-10:ℝ)
  let L:=missedLabels w D root Γ K lo hi e n
  let F:=primeTuples w D root Γ K lo hi e n
  let b (u:Word w D n) (j:Fin n) := upper w D (u j)
  have hpos:=Real.rpow_pos_of_pos (zero_lt_one.trans hw) δ
  have hOne (u:Word w D n) (j:Fin n) := cells_fit hw hg (u j)
  have hH:=hrel n L (fun u j => repr u j) b
    (fun u _ j => ⟨(hOne u j).1,(hOne u j).2.1,(hOne u j).2.2.1,(hOne u j).2.2.2.2⟩)
    (fun _ _ _ _ huv => labels_separated hw hg huv)
  have hsum : 0 ≤ ∑ u ∈ L, ∏ j, (Real.log (b u j)-Real.log (repr u j)) :=
    sum_nonneg (fun u _ => prod_nonneg (fun j _ => sub_nonneg.mpr
      (Real.log_le_log (hpos.trans_le (hOne u j).1) (hOne u j).2.1)))
  calc
    _ ≤ ∑ f ∈ F, 1/((∏ i, f i:ℕ):ℝ) := by
      apply Finset.sum_image_le_of_nonneg
      intro x _
      positivity
    _ ≤ _ := hH
    _ ≤ _ := mul_le_mul_of_nonneg_right (original_horizon_factor hw2 hn) hsum
end
end DotJac20261227.Eq1916OriginalLabels


