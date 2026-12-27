import DotJac20261227.Eq1946ActualSchemeCofactorGeometry
import DotJac20261227.Eq1946ActualSchemeCoveredBox

/-! Literal common radius/parity across a labelled prime box and all its
genuine marked visited witnesses. This supplies the true R_d, e0 of (1951)
without a fixed stop history assumption. -/
namespace DotJac20261227.Eq1946ActualSchemeStateFields
open Finset Filter Real
open scoped BigOperators Topology Classical
open DotJac20261227.Eq1946ActualSchemeCofactorGeometry
open DotJac20261227.Eq1946ActualSchemeCoveredBox DotJac20261227.Eq1946ActualSchemePairExact
open DotJac20261227.Eq1946ActualSchemeMarkedTransport DotJac20261227.Eq1946ActualSchemeBoxTransport
open DotJac20261227.Eq1916OriginalLabels DotJac20261227.Eq1949CofactorProducts
open DotJac20261227.DayCanonicalFinalCore177 DotJac20261227.DayCanonicalOuterMass1911
open DotJac20261227.DayCanonicalCriticalActual170 DotJac20261227.DayCanonicalActualOuterLow1912
open DotJac20261227.DayScheduledOuter170 DotJac20261227.DayGenuineRoot170
open DotJac20261227.DayPathFamilies170 DotJac20261227.DayProductTraceMass170
open DotJac20261227.DayFirstStop170 DotJac20261227.DayStateSemantics170
open DotJac20261227.DaySourceGrid170 DotJac20261227.MorningEqualLogBins170
open DotJac20261227.DayCutoffs170 DotJac20261227.Eq1908OriginalGrid
noncomputable section
set_option maxHeartbeats 4000000

/-- Every true marked witness with the same box product has the original
shared radius and parity, and exact original selected prime set. -/
theorem actual_marked_state_fields {d lam δ α₁ α₂ α₃:ℝ}
    (hd:0<d) (hlam:0<lam) (hδ:0<δ) (hδ':δ<1):
    ∀ᶠ z:ℝ in atTop,∀A:ℕ→ℕ,∀n:ℕ,n+1≤⌈100*log (log z)⌉₊ →
      ∀u:Word (log z) ((log z)^δ) (n+1),StrictAnti u → ∀j:Fin (n+1),
      ∀pq∈markedPairs d lam δ α₁ α₂ α₃ z A u j,∀t∈markedBad d lam δ α₁ α₂ α₃ z A,
      primeProduct t.1=pq.1*pq.2 →
      let w:=log z
      let Y:=Yd d z
      let U:=cutoff w δ
      outerR Y lam z δ t=initial Y lam z-∑i,(repr u i-w^(-10:ℝ)) ∧
      t.2.2=parityAt true (n+1) ∧
      pq.1∈t.1 ∧ pq.2.primeFactors=t.1.erase pq.1 ∧ U<(pq.1:ℝ) ∧
      (∀p∈pq.2.primeFactors,U<(p:ℝ)) ∧ Qplus u j≤2*(pq.2:ℝ) := by
  filter_upwards [actual_outer_low_fields hd hδ hδ' hlam,
    actual_cofactor_box_geometry (α₁:=α₁) (α₂:=α₂) (α₃:=α₃) hd hlam hδ hδ',
    tendsto_log_atTop.eventually (gap_eventually hδ'),
    tendsto_log_atTop.eventually (eventual_grid hδ'),tendsto_log_atTop.eventually_ge_atTop (1100:ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (1:ℝ)] with z hfields hboxgeom hg hgrid hw hv
  intro A n hn u hu j pq hpq t ht hprod
  dsimp only
  let w:=log z
  let v:=log w
  let Y:=Yd d z
  let U:=cutoff w δ
  let all:=outer ⌊U⌋₊ ⌊z⌋₊
  let rows:=keep (initial Y lam z) (1/w^10) (tag w δ)
  let stop:=genuineStop d lam δ α₁ α₂ α₃ z A
  have hw1:1<w:=by linarith
  have hw0:0<w:=by linarith
  change 1≤v at hv
  have hstep:0≤MorningEqualLogBins170.step w δ:=by
    rw [←DotJac20261227.Eq1908GridAlignment.step_eq hw0]
    exact (show 0≤w^(-20:ℝ)/2 by positivity).trans (step_bounds hw1 hg).2.1
  have hrows:∀s Q,rows s Q⊆Q:=fun _ _=>filter_subset ..
  have hshort:=marked_subset_short d lam δ α₁ α₂ α₃ z A ht
  obtain ⟨hvisit,_,_,hlow⟩:=mem_filter.mp hshort
  have hvisit':t∈visit stop rows false all.card ∅ all true:=hvisit
  obtain ⟨_hY,hselected,_⟩:=hfields stop t hvisit hlow
  have hP:= (mem_filter.mp hpq).1
  have hP':pq∈boxPairs u j:=hP
  rw [←split_image_exact] at hP'
  obtain ⟨f,hf,he⟩:=mem_image.mp hP'
  have hprod':primeProduct t.1=∏i,f i:=by rw [split_product j f,he];exact hprod
  obtain ⟨_hfPr,hfAnti,hfac⟩:=tuple_product_factors hw1 hg hu hf
  have hset:t.1=univ.image f:=(Nat.primeFactors_prod (fun p hp=>(hselected p hp).1)).symm.trans ((congrArg Nat.primeFactors hprod').trans hfac)
  have hcard:t.1.card=n+1:=by rw [hset,card_image_of_injOn hfAnti.injective.injOn,card_univ,Fintype.card_fin]
  have hsum:outerR Y lam z δ t=initial Y lam z-∑i,(repr u i-w^(-10:ℝ)):=by
    unfold outerR param
    rw [hset,sum_image hfAnti.injective.injOn,gamma_eq hw0]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [(tuple_numbered hw1 hgrid hstep u hf i).2]
  have hpar:t.2.2=parityAt true (n+1):=by
    rw [(visited_state stop rows hrows false all.card all hvisit').2.2,hcard]
    by_cases h:Even (n+1)
    · simp [parityAt,h,Nat.even_iff.mp h]
    · have hn':(n+1)%2≠0:=fun he=>h (Nat.even_iff.mpr he)
      simp [parityAt,h,hn']
  obtain ⟨hp,_hq,_hcop,_⟩:=pair_actual_primes hw1 hg u hu j pq hP
  have hpMem:pq.1∈t.1:=prime_dvd_selected hp t.1 (fun p hp=>(hselected p hp).1) (hprod.symm ▸ dvd_mul_right pq.1 pq.2)
  have hqEq:pq.2=primeProduct (t.1.erase pq.1):=by
    have hh := Finset.mul_prod_erase t.1 (fun p:ℕ=>p) hpMem
    change pq.1*primeProduct (t.1.erase pq.1)=primeProduct t.1 at hh
    exact (Nat.eq_of_mul_eq_mul_left hp.pos (hh.trans hprod)).symm
  have hqfac:pq.2.primeFactors=t.1.erase pq.1:=by
    rw [hqEq]
    exact Nat.primeFactors_prod (fun p hp=>(hselected p (mem_of_mem_erase hp)).1)
  have hlarge : ∀p∈pq.2.primeFactors,U<(p:ℝ):=by
    intro p hp
    rw [hqfac] at hp
    exact (hselected p (mem_of_mem_erase hp)).2
  obtain ⟨_,_,_,_,_,_,hRatio,_,hQrange,_,_⟩:=hboxgeom A n hn u hu j ⟨pq,hpq⟩
  have hqC:pq.2∈cofactorAt u j:=(mem_product.mp hP).2
  have hLle:Qminus u j≤(pq.2:ℝ):=(hQrange pq.2 hqC).1
  have hcap:(n:ℝ)≤101*v:=by
    have hh:(n:ℝ)≤(⌈100*v⌉₊:ℝ):=by exact_mod_cast Nat.le_of_succ_le hn
    have hc:=Nat.ceil_lt_add_one (show 0≤100*v by positivity)
    linarith only [hh,hc,hv]
  have hsmall:(n:ℝ)*w^(-20:ℝ)≤1/2:=by
    have hvw:v≤w:=by linarith [log_le_sub_one_of_pos hw0]
    have hpow:w^(-20:ℝ)≤1/w^2:=by
      rw [show 1/w^2=w^(-2:ℝ) by rw [rpow_neg hw0.le,show (2:ℝ)=(2:ℕ) by norm_num,rpow_natCast,one_div]]
      exact rpow_le_rpow_of_exponent_le hw1.le (by norm_num)
    calc
      _≤101*v*(1/w^2):=mul_le_mul hcap hpow (by positivity) (by positivity)
      _≤101*w*(1/w^2):=by gcongr
      _=101/w:=by field_simp
      _≤_:= (div_le_iff₀ hw0).mpr (by linarith)
  have hlog2:(1/2:ℝ)≤log 2:=by
    have hh:=log_le_sub_one_of_pos (show 0<(2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at hh
    norm_num at hh
    linarith
  have hE:exp ((n:ℝ)*w^(-20:ℝ))≤2:=(exp_le_exp.mpr (hsmall.trans hlog2)).trans_eq (exp_log (by norm_num))
  refine ⟨hsum,hpar,hpMem,hqfac,(hselected _ hpMem).2,hlarge,?_⟩
  exact hRatio.trans (mul_le_mul hE hLle (by unfold Qminus lowerProduct;positivity) (by norm_num))

end
end DotJac20261227.Eq1946ActualSchemeStateFields
