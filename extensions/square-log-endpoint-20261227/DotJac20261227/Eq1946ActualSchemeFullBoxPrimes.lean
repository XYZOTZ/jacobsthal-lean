import DotJac20261227.Eq1946ActualSchemeNamedCell
import DotJac20261227.Eq1946ActualSchemeCoveredBox

/-! Actual complete box prime and cofactor factor-set properties, not
just the subset witnessed by genuinely marked states. -/
namespace DotJac20261227.Eq1946ActualSchemeFullBoxPrimes
open Finset Real
open scoped BigOperators Classical
open DotJac20261227.Eq1946ActualSchemeBoxTransport DotJac20261227.Eq1946ActualSchemePairExact
open DotJac20261227.Eq1946ActualSchemeCoveredBox
open DotJac20261227.Eq1949CofactorProducts DotJac20261227.Eq1916OriginalLabels
open DotJac20261227.Eq1908OriginalGrid DotJac20261227.Eq1908SelectedCells
open DotJac20261227.Eq1908PrimeCells DotJac20261227.Eq1909ActualResiduals
open DotJac20261227.DaySourceGrid170 DotJac20261227.MorningEqualLogBins170
noncomputable section

theorem cell_outer_primes {w δ:ℝ} (hw:1<w) (hg:w^(-20:ℝ)≤w-w^δ*log w)
    {n:ℕ} (u:Word w (w^δ) n) (i:Fin n) {p:ℕ} (hp:p∈designatedBin u i) :
    p.Prime ∧ cutoff w δ<(p:ℝ) := by
  have hh: p∈actualBin w (repr u i) (upper w (w^δ) (u i)):=hp
  obtain ⟨hp',hlo,_⟩:=(actual_bin_mem hw _ _ _).mp hh
  have hd:w^δ≤repr u i:=(cells_fit hw hg (u i)).1
  have hcut:cutoff w δ=w^(w^δ):=edge_zero w δ (zero_lt_one.trans hw)
  refine ⟨hp',?_⟩
  rw [hcut]
  exact (rpow_le_rpow_of_exponent_le hw.le hd).trans_lt hlo

theorem full_box_outer_primes {w δ:ℝ} (hw:1<w) (hg:w^(-20:ℝ)≤w-w^δ*log w)
    {n:ℕ} (u:Word w (w^δ) n) (hu:StrictAnti u) (j:Fin n) {pq:ℕ×ℕ} (hpq:pq∈boxPairs u j):
    pq.1.Prime ∧ cutoff w δ<(pq.1:ℝ) ∧ Squarefree pq.2 ∧ pq.2.Coprime pq.1 ∧
      ∀p∈pq.2.primeFactors,p.Prime ∧ cutoff w δ<(p:ℝ) := by
  obtain ⟨hp,hq,hcop,hfac⟩:=pair_actual_primes hw hg u hu j pq hpq
  obtain ⟨hpP,_⟩:=mem_product.mp hpq
  refine ⟨hp,(cell_outer_primes hw hg u j hpP).2,hq,hcop,?_⟩
  intro p hp'
  obtain ⟨i,_,hi⟩:=hfac p hp'
  exact cell_outer_primes hw hg u i hi

/-- Every actual cofactor in the independent box has all prime factors
above U, and is coprime to *every* allowable designated prime. -/
theorem actual_cofactor_outer_primes {w δ:ℝ} (hw:1<w) (hg:w^(-20:ℝ)≤w-w^δ*log w)
    {n:ℕ} (u:Word w (w^δ) n) (hu:StrictAnti u) (j:Fin n) {q:ℕ} (hq:q∈cofactorAt u j):
    0<q ∧ Squarefree q ∧ (∀p∈q.primeFactors,p.Prime ∧ cutoff w δ<(p:ℝ)) ∧
      ∀p∈designatedBin u j,q.Coprime p := by
  obtain ⟨f,hf,he⟩:=mem_image.mp hq
  have hpair:splitTuple j f∈boxPairs u j:=by
    rw [←split_image_exact]
    exact mem_image.mpr ⟨f,hf,rfl⟩
  obtain ⟨_,_,hsq,_,hfac⟩:=full_box_outer_primes hw hg u hu j hpair
  have he':(splitTuple j f).2=q:=he
  rw [he'] at hsq hfac
  have hpos:0<q:=by
    rw [←he]
    unfold restProduct
    exact prod_pos (fun i _=>(cell_outer_primes hw hg u i (Fintype.mem_piFinset.mp hf i)).1.pos)
  refine ⟨hpos,hsq,hfac,?_⟩
  intro p hp
  exact (full_box_outer_primes hw hg u hu j (pq:=(p,q)) (mem_product.mpr ⟨hp,hq⟩)).2.2.2.1

end
end DotJac20261227.Eq1946ActualSchemeFullBoxPrimes
