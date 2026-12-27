import DotJac20261227.Eq1946ActualSchemeLowProduct
import DotJac20261227.Eq1946ActualSchemeNamedCell

/-! The original finite cofactor population, its tight exponential
enclosure S=Qplus, and the common (1951) physical product scales for every
nonempty actual marked-pair box. -/
namespace DotJac20261227.Eq1946ActualSchemeCofactorGeometry
open Finset Filter Real
open scoped Topology BigOperators Classical
open DotJac20261227.Eq1946ActualSchemeLowProduct DotJac20261227.Eq1946ActualSchemeNamedCell
open DotJac20261227.Eq1946ActualSchemePairExact DotJac20261227.Eq1946ActualSchemeMarkedTransport
open DotJac20261227.Eq1946ActualSchemeBoxTransport DotJac20261227.Eq1949CofactorProducts
open DotJac20261227.Eq1916OriginalLabels DotJac20261227.Eq1908OriginalGrid
open DotJac20261227.Eq1908SelectedCells DotJac20261227.Eq1908PrimeCells DotJac20261227.Eq1909ActualResiduals
open DotJac20261227.Eq1952ActualTable
open DotJac20261227.DayCanonicalFinalCore177 DotJac20261227.DayCanonicalOuterMass1911
open DotJac20261227.DayCanonicalCriticalActual170 DotJac20261227.DayProductTraceMass170
open DotJac20261227.DayCanonicalCommonScale1951
open DotJac20261227.MorningStopTrace177 DotJac20261227.MorningStopCertifiedPath177
open DotJac20261227.MorningStopScales177
noncomputable section
set_option maxHeartbeats 5000000

def Qminus {w D:ℝ} {n:ℕ} (u:Word w D (n+1)) (j:Fin (n+1)):=lowerProduct (removeWord u j)
def Qplus {w D:ℝ} {n:ℕ} (u:Word w D (n+1)) (j:Fin (n+1)):=upperProduct (removeWord u j)

theorem full_lower_split {w D:ℝ} {n:ℕ} (u:Word w D (n+1)) (j:Fin (n+1)):
    lowerProduct u=cellR u j*Qminus u j := by
  unfold lowerProduct cellR Qminus
  rw [Fin.prod_univ_succAbove _ j]
  rfl

theorem full_upper_split {w D:ℝ} {n:ℕ} (u:Word w D (n+1)) (j:Fin (n+1)):
    upperProduct u=w^(upper w D (u j))*Qplus u j := by
  unfold upperProduct Qplus
  rw [Fin.prod_univ_succAbove _ j]
  rfl

theorem cofactor_positive {w D:ℝ} (hw:0<w) {n:ℕ} (u:Word w D (n+1)) (j:Fin (n+1)):
    0<Qminus u j ∧ 0<Qplus u j := by
  unfold Qminus Qplus lowerProduct upperProduct
  exact ⟨prod_pos (fun _ _=>rpow_pos_of_pos hw _),prod_pos (fun _ _=>rpow_pos_of_pos hw _)⟩

/-- Actual full pq enclosure for every independent pair in this box,
exactly the common source interval premise used in (1951). -/
theorem full_pair_enclosure {w D:ℝ} (hw:1<w) (hg:w^(-20:ℝ)≤w-D*log w)
    {n:ℕ} (u:Word w D (n+1)) (j:Fin (n+1)) {pq:ℕ×ℕ} (hp: pq∈boxPairs u j):
    cellR u j*Qminus u j≤(pq.1*pq.2:ℕ) ∧
      (pq.1*pq.2:ℕ)≤exp (((n+1:ℕ):ℝ)*w^(-20:ℝ))*(cellR u j*Qminus u j) := by
  rw [←split_image_exact] at hp
  obtain ⟨f,hf,rfl⟩:=mem_image.mp hp
  have hprod:(∏i,f i)∈cofactorChoices u:=mem_image.mpr ⟨f,hf,rfl⟩
  obtain ⟨hlo,hhi⟩:=cofactor_bounds hw u hprod
  rw [split_product j f,full_lower_split] at hlo
  rw [split_product j f] at hhi
  have h:=cofactor_endpoint_ratio hw hg u
  rw [full_lower_split] at h
  exact ⟨hlo,hhi.trans h⟩

/-- Tight cofactor source S=Qplus and exact lower/upper cofactor geometry. No
assumption that all independent replacements are nonterminal visited
states: one actual marked witness supplies the size bound for the
complete independent label box. -/
theorem actual_cofactor_box_geometry {d lam δ α₁ α₂ α₃:ℝ}
    (hd:0<d) (hlam:0<lam) (hδ:0<δ) (hδ':δ<1):
    ∀ᶠ z:ℝ in atTop,∀A:ℕ→ℕ,∀n:ℕ,n+1≤⌈100*log (log z)⌉₊ →
      ∀u:Word (log z) ((log z)^δ) (n+1),StrictAnti u → ∀j:Fin (n+1),
      (markedPairs d lam δ α₁ α₂ α₃ z A u j).Nonempty →
      let w:=log z
      let v:=log w
      let R:=cellR u j
      let P:=designatedBin u j
      let Q:=cofactorAt u j
      let S:=Qplus u j
      let L:=Qminus u j
      designatedOK u j ∧ Q=cofactorChoices (removeWord u j) ∧
      0<L ∧ 0<R ∧
      exp ((19/10:ℝ)*w)≤S ∧ S≤exp ((21/10:ℝ)*w) ∧
      S≤exp ((n:ℝ)*w^(-20:ℝ))*L ∧ S*exp (-2323*v^2)≤(Q.card:ℝ) ∧
      (∀q∈Q,L≤(q:ℝ) ∧ (q:ℝ)≤S) ∧
      (∀pq∈boxPairs u j,R*L≤(pq.1*pq.2:ℕ) ∧
        (pq.1*pq.2:ℕ)≤exp (enclosure w)*(R*L)) ∧
      ((sourceTable w (repr u j) S P (fun p=>(A p:ℤ))).card:ℝ)≤w^67 := by
  filter_upwards [actual_low_product_bounds hd hlam hδ hδ',
    tendsto_log_atTop.eventually (actual_cofactor_geometry hδ hδ'),
    tendsto_log_atTop.eventually (actual_table_card hδ),
    tendsto_log_atTop.eventually (gap_eventually hδ'),
    tendsto_log_atTop.eventually_ge_atTop (1100:ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (1:ℝ)] with z hprod hco htable hg hw hv
  intro A n hn u hu j hnonempty
  dsimp only
  let w:=log z
  let v:=log w
  let Y:=Yd d z
  let R:=cellR u j
  let P:=designatedBin u j
  let Q:=cofactorAt u j
  let S:=Qplus u j
  let L:=Qminus u j
  let a:=repr u j
  let b:=upper w (w^δ) (u j)
  have hw1:1<w:=by linarith
  have hw0:0<w:=by linarith
  change 1≤v at hv
  have hv0:0<v:=by linarith
  have hR0:0<R:=rpow_pos_of_pos hw0 _
  obtain ⟨hL0,hS0⟩:=cofactor_positive hw0 u j
  obtain ⟨pq,hpq⟩:=hnonempty
  have hbox: pq∈boxPairs u j:=(mem_filter.mp hpq).1
  obtain ⟨hpP,hqQ⟩:=mem_product.mp hbox
  have hQeq:Q=cofactorChoices (removeWord u j):=cofactor_remove_exact u j ⟨pq.1,hpP⟩
  obtain ⟨hp,_hq,_hcop,hname,t,ht,_hcard,hpt,hqEq,_hqfac⟩:=marked_pair_witness hw1 hg hu j hpq
  have hprodEq:primeProduct t.1=pq.1*pq.2:=by
    rw [hqEq]
    exact (Finset.mul_prod_erase t.1 (fun p:ℕ=>p) hpt).symm
  have hshort:=marked_subset_short d lam δ α₁ α₂ α₃ z A ht
  obtain ⟨hvisit,_,_,hlow⟩:=mem_filter.mp hshort
  have hpb:=hprod (genuineStop d lam δ α₁ α₂ α₃ z A) t hvisit hlow
  rw [hprodEq,Nat.cast_mul] at hpb
  have hn':n≤⌈100*v⌉₊:=Nat.le_of_succ_le hn
  obtain ⟨hRatio,hQnum,hQrange⟩:=hco n hn' (removeWord u j) (remove_strictAnti u hu j)
  have hQrange':∀q∈Q,L≤(q:ℝ) ∧ (q:ℝ)≤S:=by
    simpa only [Q,L,S,hQeq,Qminus,Qplus] using hQrange
  have hQnum':S*exp (-2323*v^2)≤(Q.card:ℝ):=by
    rw [hQeq]
    exact hQnum
  obtain ⟨ha,hab,hmin,hmax,hend⟩:=cells_fit hw1 hg (u j)
  have hahi:a≤w/v/100:=hname.2
  have hahi':a*v≤w/100:=by
    have hh:=mul_le_mul_of_nonneg_right hahi hv0.le
    rwa [show w/v/100*v=w/100 by field_simp] at hh
  have hξ1:w^(-20:ℝ)≤1:=rpow_le_one_of_one_le_of_nonpos hw1.le (by norm_num)
  have hbhi:b*v≤w/50:=by
    change (b-a)*v≤w^(-20:ℝ) at hmax
    linarith only [hmax,hahi',hξ1,hw]
  have hpupper:(pq.1:ℝ)≤exp (w/50):=by
    have hp':pq.1∈actualBin w a b:=hpP
    refine ((actual_bin_mem hw1 _ _ _).mp hp').2.2.trans ?_
    rw [rpow_def_of_pos hw0, mul_comm]
    exact exp_le_exp.mpr hbhi
  have hppos:0<(pq.1:ℝ):=by exact_mod_cast hp.pos
  have hqlo:exp ((19/10:ℝ)*w)≤(pq.2:ℝ):=by
    apply (mul_le_mul_iff_left₀ hppos).mp
    rw [mul_comm (exp ((19/10:ℝ)*w)),mul_comm (pq.2:ℝ)]
    calc
      _≤exp (w/50)*exp ((19/10:ℝ)*w):=mul_le_mul_of_nonneg_right hpupper (by positivity)
      _≤exp ((198/100:ℝ)*w):=by rw [←exp_add];exact exp_le_exp.mpr (by linarith)
      _≤_:=hpb.1
  have hSlo := hqlo.trans (hQrange' pq.2 hqQ).2
  have hLfull : lowerProduct u≤(pq.1:ℝ)*(pq.2:ℝ):=by
    have hh:=(full_pair_enclosure hw1 hg u j hbox).1
    rw [Nat.cast_mul] at hh
    rw [full_lower_split]
    exact hh
  have hncap:((n+1:ℕ):ℝ)≤101*v:=by
    have hh:((n+1:ℕ):ℝ)≤(⌈100*v⌉₊:ℝ):=by exact_mod_cast hn
    have hceil:=Nat.ceil_lt_add_one (show 0≤100*v by positivity)
    linarith only [hh,hceil,hv]
  have hη : ((n+1:ℕ):ℝ)*w^(-20:ℝ)≤w/10:=by
    have hvw:v≤w:=by linarith [log_le_sub_one_of_pos hw0]
    have hpow:w^(-20:ℝ)≤1/w:=by rw [one_div,←rpow_neg_one];exact rpow_le_rpow_of_exponent_le hw1.le (by norm_num)
    calc
      _≤101*v*(1/w):=mul_le_mul hncap hpow (by positivity) (by positivity)
      _≤101*w*(1/w):=by gcongr
      _=101:=by field_simp
      _≤_:=by linarith
  have hupperProduct:upperProduct u≤exp ((21/10:ℝ)*w):=by
    calc
      _≤exp (((n+1:ℕ):ℝ)*w^(-20:ℝ))*lowerProduct u:=cofactor_endpoint_ratio hw1 hg u
      _≤exp (w/10)*(exp (2*w)):=mul_le_mul (exp_le_exp.mpr hη)
        (hLfull.trans hpb.2) (by unfold lowerProduct;positivity) (exp_pos _).le
      _=_:=by rw [←exp_add]; congr 1;ring
  have hSup:S≤exp ((21/10:ℝ)*w):=by
    apply le_trans _ hupperProduct
    rw [full_upper_split]
    have hb0:0≤b:=(rpow_nonneg hw0.le δ).trans (ha.trans hab)
    exact le_mul_of_one_le_left hS0.le (one_le_rpow hw1.le hb0)
  have hfull :∀pq∈boxPairs u j,R*L≤(pq.1*pq.2:ℕ) ∧ (pq.1*pq.2:ℕ)≤exp (enclosure w)*(R*L):=by
    intro pq hpq
    obtain ⟨hlo,hhi⟩:=full_pair_enclosure hw1 hg u j hpq
    refine ⟨hlo,hhi.trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply exp_le_exp.mpr
    unfold enclosure
    rw [rpow_neg hw0.le,show (20:ℝ)=(20:ℕ) by norm_num,rpow_natCast,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  have hαa:w/(100000*v^3)≤a:=by
    have hh:=hname.1
    change w/v/(10^5*v^2)≤a at hh
    convert hh using 1
    field_simp
    ring
  have hT:=htable a b S ha hab hαa hmin hend hS0.le
    (hSup.trans (exp_le_exp.mpr (by linarith))) (fun p=>(A p:ℤ))
  exact ⟨hname,hQeq,hL0,hR0,hSlo,hSup,hRatio,hQnum',hQrange',hfull,hT⟩

end
end DotJac20261227.Eq1946ActualSchemeCofactorGeometry
