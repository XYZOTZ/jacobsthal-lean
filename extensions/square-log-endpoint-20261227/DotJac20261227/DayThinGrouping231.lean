import DotJac20261227.DayThinActualRetention230
import DotJac20261227.Eq1946ActualSchemeFinite
import DotJac20261227.Eq175Numeric
import DotJac20261227.Eq175Grouping

open Real Filter Finset
open scoped Topology BigOperators
namespace DotJac20261227.DayThinGrouping231
open DotJac20261227.Eq1946ActualSchemeFinite
open DotJac20261227.Eq175Grouping DotJac20261227.Eq175Numeric
noncomputable section
open Classical

/-- Actual (1931) for the same descending numeric sampled columns used
by the independent-residue variance branch. No group weight or arbitrary
population size is assumed beyond the literal qualification tests. -/
theorem actual_grouping_budget {δ:ℝ} (hδ:0 < δ) (hδ1:δ < 1) :
    ∀ᶠ w:ℝ in atTop,∀ (L:Fin (height w)→Finset ℕ),
      (∀i,L i ⊆ testP w δ)→
      (∀(i:Fin (height w)) (z:ℤ),∑p∈(L i).filter (fun p=>⌊log (x w p)⌋=z),Δ w p/(p:ℝ) ≤ 3)→
      ∀(m:ℕ) (hm:m ≤ height w) (F:Finset (Fin m → Coord L)),
      (∀f∈F,StrictMono f ∧ ∀i,f i∈layer L (Fin.castLE hm i))→
      (∑f∈F,∏i,Δ w (value L (f i))/(value L (f i):ℝ)) ≤ w^16 := by
  filter_upwards [DotJac20261227.DayThinRates230.actual_x_bounds hδ,
    DotJac20261227.DayThinRates230.actual_sampling_rates hδ hδ1,
    eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop (6:ℝ)] with w hx hrate hw hv
  intro L hL hQ m hm F hF
  have hp:∀p : Coord L,0 < value L p:=fun p=>(support_prime L w δ hL p).pos
  have hx0:∀p : Coord L,0 < x w (value L p):=by
    intro p
    have ht:=hx _ (support_test L w δ hL p)
    exact (show (0:ℝ) < 9/10 by norm_num).trans_le ht.2.1
  have hf:∀p : Coord L,(-1:ℤ) ≤ ⌊log (x w (value L p))⌋  ∧ 
      ⌊log (x w (value L p))⌋ ≤ (⌈log w⌉₊:ℤ):=by
    intro p
    exact floor_logx_bounds hw hδ1.le _ (hx _ (support_test L w δ hL p)).2.1
      (hx _ (support_test L w δ hL p)).2.2
  let A:=fun i:Fin m=>layer L (Fin.castLE hm i)
  let τ:=fun p : Coord L=>Δ w (value L p)/(value L p:ℝ)
  let g:=group L w hf
  have hτ:∀p : Coord L,0 ≤ τ p:=by
    intro p
    have hh:= (hrate _ (support_test L w δ hL p)).2.2.2.2.2.1
    exact div_nonneg (zero_lt_one.trans hh).le (Nat.cast_nonneg _)
  have hg:Monotone g:=actual_group_monotone L w hw hp hx0 hf
  have hgood:∀(i:Fin m) (j:Fin (G (log w))),∑p∈(A i).filter (fun p=>g p=j),τ p ≤ 3:=
    fun i j=>actual_layer_weight L w hf hQ (Fin.castLE hm i) j
  have hbound:=layer_groups F A τ g 3 (by norm_num) hτ hg hF hgood
  have hv0:0 ≤ log w:=by linarith
  have hM:(m:ℝ) ≤ 8*log w+1:=
    (by exact_mod_cast hm : (m:ℝ) ≤ (height w:ℝ)).trans (Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*log w)).le
  have hG:(G (log w):ℝ) ≤ log w+4:=by
    unfold G
    push_cast
    have hh:=Nat.ceil_lt_add_one hv0
    linarith
  calc
    _ ≤ 3^m*(2:ℝ)^(m+G (log w)):=hbound
    _ ≤ exp (16*log w):=source_grouping_budget (log w) hv m _ hM hG
    _=w^16:=by rw [←Real.rpow_natCast,Real.rpow_def_of_pos (zero_lt_one.trans hw)]; congr 1; ring

#print axioms actual_grouping_budget
end
end DotJac20261227.DayThinGrouping231
