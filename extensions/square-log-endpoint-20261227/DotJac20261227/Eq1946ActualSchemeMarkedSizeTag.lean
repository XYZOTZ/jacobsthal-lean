import DotJac20261227.Eq1946ActualSchemeStateFields
import DotJac20261227.Eq1946ActualSchemeFullBoxPrimes

/-! The true marked denominator is no larger than the physical source
length Y, and every product prime's numbered representative is at most
its literal logarithmic exponent. -/
namespace DotJac20261227.Eq1946ActualSchemeMarkedSizeTag
open Finset Filter Real
open scoped Topology BigOperators Classical
open DotJac20261227.Eq1946ActualSchemeNamedCell DotJac20261227.Eq1946ActualSchemePairExact
open DotJac20261227.Eq1946ActualSchemeFullBoxPrimes DotJac20261227.Eq1946ActualSchemeCoveredBox
open DotJac20261227.Eq1946ActualSchemeMarkedTransport DotJac20261227.Eq1946ActualSchemeBoxTransport
open DotJac20261227.Eq1916OriginalLabels DotJac20261227.Eq1949CofactorProducts
open DotJac20261227.Eq1908OriginalGrid DotJac20261227.Eq1908SelectedCells
open DotJac20261227.Eq1908PrimeCells DotJac20261227.Eq1909ActualResiduals
open DotJac20261227.DayCanonicalFinalCore177 DotJac20261227.DayCanonicalOuterMass1911
open DotJac20261227.DayCanonicalCriticalActual170 DotJac20261227.DayCanonicalCommonScale1951
open DotJac20261227.DayCanonicalActualOuterLow1912 DotJac20261227.DayProductTraceMass170
open DotJac20261227.DaySourceGrid170 DotJac20261227.MorningEqualLogBins170
noncomputable section
set_option maxHeartbeats 3000000

/-- Real exponent lower label property for the complete independent
prime box, as opposed to a hypothetical selected state. -/
theorem actual_box_tag_lower {w δ:ℝ} (hw:1<w) (hg:w^(-20:ℝ)≤w-w^δ*log w)
    (hgrid:0<count w δ ∧ ∀i<count w δ,0<edge w δ i ∧ edge w δ (i+1)≤exp w ∧
      1/(2*w^20)≤log (edge w δ (i+1))-log (edge w δ i) ∧
      log (edge w δ (i+1))-log (edge w δ i)≤1/w^20)
    {n:ℕ} (u:Word w (w^δ) n) (hu:StrictAnti u) (j:Fin n) {pq:ℕ×ℕ}
    (hpq:pq∈boxPairs u j) :
    ∀p∈(pq.1*pq.2).primeFactors,tag w δ p≤log (p:ℝ)/log w := by
  have hw0:=zero_lt_one.trans hw
  have hstep:0≤MorningEqualLogBins170.step w δ:=by
    rw [←DotJac20261227.Eq1908GridAlignment.step_eq hw0]
    exact (show 0≤w^(-20:ℝ)/2 by positivity).trans (step_bounds hw hg).2.1
  rw [←split_image_exact] at hpq
  obtain ⟨f,hf,rfl⟩:=mem_image.mp hpq
  obtain ⟨_,_,hfac⟩:=tuple_product_factors hw hg hu hf
  intro p hp
  rw [←split_product j f,hfac] at hp
  obtain ⟨i,_,rfl⟩:=mem_image.mp hp
  rw [(tuple_numbered hw hgrid hstep u hf i).2]
  have hi : f i∈actualBin w (repr u i) (upper w (w^δ) (u i)):=Fintype.mem_piFinset.mp hf i
  have hlo:=((actual_bin_mem hw _ _ _).mp hi).2.1
  have hlog:=log_lt_log (rpow_pos_of_pos hw0 _) hlo
  rw [log_rpow hw0] at hlog
  exact (le_div_iff₀ (log_pos hw)).mpr hlog.le

theorem actual_marked_size_tag {d lam δ α₁ α₂ α₃:ℝ}
    (hd:0<d) (hlam:0<lam) (hδ:0<δ) (hδ':δ<1) :
    ∀ᶠ z:ℝ in atTop,∀ A:ℕ→ℕ,∀n:ℕ,∀ u:Word (log z) ((log z)^δ) n,StrictAnti u →
      ∀j:Fin n,∀pq∈markedPairs d lam δ α₁ α₂ α₃ z A u j,
      let w:=log z
      let Y:=Yd d z
      (pq.1*pq.2:ℕ)≤Y ∧ pq.2≤Y ∧ cellR u j*(pq.2:ℝ)≤(Y:ℝ) ∧
      ∀p∈(pq.1*pq.2).primeFactors,tag w δ p≤log (p:ℝ)/log w := by
  filter_upwards [low_length_large hd hδ hδ' hlam,actual_outer_low_fields hd hδ hδ' hlam,
    tendsto_log_atTop.eventually (gap_eventually hδ'),
    tendsto_log_atTop.eventually (eventual_grid hδ'),
    tendsto_log_atTop.eventually_gt_atTop (1:ℝ)] with z hlen hfields hg hgrid hw
  intro A n u hu j pq hpq
  dsimp only
  let w:=log z
  let Y:=Yd d z
  have hb: pq∈boxPairs u j:=(mem_filter.mp hpq).1
  obtain ⟨hp,_hq,_hcop,_hname,t,ht,_hcard,hpt,hqEq,_hfac⟩:=marked_pair_witness hw hg hu j hpq
  have hprodEq:primeProduct t.1=pq.1*pq.2:=by
    rw [hqEq]
    exact (Finset.mul_prod_erase t.1 (fun p:ℕ=>p) hpt).symm
  obtain ⟨hvisit,_,_,hlow⟩:=mem_filter.mp (marked_subset_short d lam δ α₁ α₂ α₃ z A ht)
  let stop:=genuineStop d lam δ α₁ α₂ α₃ z A
  obtain ⟨hY,hsel,_⟩:=hfields stop t hvisit hlow
  obtain ⟨_hlen0,hlog⟩:=hlen stop t hvisit hlow
  have hY0:0<(Y:ℝ):=by exact_mod_cast hY
  have hqPos:0<pq.2:=by
    rw [hqEq]
    exact prod_pos (fun p hp=>(hsel p (mem_of_mem_erase hp)).1.pos)
  have hpqPos:0<((pq.1*pq.2:ℕ):ℝ):=by exact_mod_cast Nat.mul_pos hp.pos hqPos
  have hlog' : 100≤log ((Y:ℝ)/(pq.1*pq.2:ℕ))/log w:=by
    have hh:((pq.1*pq.2:ℕ):ℝ)=∏p∈t.1,(p:ℝ):=by rw [←hprodEq,primeProduct,Nat.cast_prod]
    rw [hh]
    exact hlog
  have hL:0<log ((Y:ℝ)/(pq.1*pq.2:ℕ)):=by
    have hh:100*log w≤log ((Y:ℝ)/(pq.1*pq.2:ℕ)):=(le_div_iff₀ (log_pos hw)).mp hlog'
    exact (mul_pos (show (0:ℝ)<100 by norm_num) (log_pos hw)).trans_le hh
  have hr:1≤(Y:ℝ)/(pq.1*pq.2:ℕ):=by
    have hh:=exp_le_exp.mpr hL.le
    rwa [exp_zero,exp_log (div_pos hY0 hpqPos)] at hh
  have hsize:((pq.1*pq.2:ℕ):ℝ)≤(Y:ℝ):=(one_le_div hpqPos).mp hr
  have hp1:(1:ℕ)≤pq.1:=hp.one_lt.le
  have hqle:pq.2≤pq.1*pq.2:=by
    simpa only [one_mul] using Nat.mul_le_mul_right pq.2 hp1
  have hple:cellR u j≤(pq.1:ℝ):=by
    have hp':pq.1∈designatedBin u j:=(mem_product.mp hb).1
    exact ((actual_bin_mem hw _ _ _).mp hp').2.1.le
  have hreal:cellR u j*(pq.2:ℝ)≤(Y:ℝ):=by
    refine (mul_le_mul_of_nonneg_right hple (Nat.cast_nonneg _)).trans ?_
    simpa only [Nat.cast_mul] using hsize
  have hnat:pq.1*pq.2≤Y:=by exact_mod_cast hsize
  exact ⟨hnat,hqle.trans hnat,hreal,actual_box_tag_lower hw hg hgrid u hu j hb⟩

end
end DotJac20261227.Eq1946ActualSchemeMarkedSizeTag
