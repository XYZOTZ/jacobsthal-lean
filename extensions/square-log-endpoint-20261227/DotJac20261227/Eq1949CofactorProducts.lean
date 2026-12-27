import DotJac20261227.Eq1952ActualTable
import DotJac20261227.Eq1916TrueLeaves
import DotJac20261227.DayProductTraceMass170

namespace DotJac20261227.Eq1949CofactorProducts
open Set Finset Filter Real
open scoped BigOperators Topology
open OAI.Erdos970 ErdosPrimeInputs.HarmonicPrimeMeasure
open DotJac20261227.Eq1908OriginalGrid DotJac20261227.Eq1908SelectedCells
open DotJac20261227.Eq1908PrimeCells DotJac20261227.Eq1916OriginalLabels
open DotJac20261227.Eq1909ActualResiduals DotJac20261227.DayProductTraceMass170
noncomputable section
open Classical

def lowerProduct {w D:ℝ} {n:ℕ} (u:Word w D n):ℝ:=∏j,w^(repr u j)
def upperProduct {w D:ℝ} {n:ℕ} (u:Word w D n):ℝ:=∏j,w^(upper w D (u j))
def cofactorTuples {w D:ℝ} {n:ℕ} (u:Word w D n):Finset (Fin n→ℕ):=
  Fintype.piFinset (fun j=>actualBin w (repr u j) (upper w D (u j)))
def cofactorChoices {w D:ℝ} {n:ℕ} (u:Word w D n):Finset ℕ:=
  (cofactorTuples u).image (fun f=>∏j,f j)

/-- Precise genuine cofactor product membership, keeping both endpoints. -/
theorem cofactor_bounds {w D:ℝ} (hw:1<w) {n:ℕ} (u:Word w D n)
    {q:ℕ} (hq:q∈cofactorChoices u):
    lowerProduct u≤(q:ℝ) ∧ (q:ℝ)≤upperProduct u :=by
  obtain ⟨f,hf,rfl⟩:=mem_image.mp hq
  have hmem (j:Fin n):f j∈actualBin w (repr u j) (upper w D (u j)):=
    Fintype.mem_piFinset.mp hf j
  simp only [lowerProduct,upperProduct,Nat.cast_prod]
  constructor
  · apply Finset.prod_le_prod₀
    · intro j _; positivity
    · intro j _; exact ((actual_bin_mem hw _ _ _).mp (hmem j)).2.1.le
  · apply Finset.prod_le_prod₀
    · intro j _; positivity
    · intro j _; exact ((actual_bin_mem hw _ _ _).mp (hmem j)).2.2

/-- Distinct numbered decreasing cells give a true prime-product injection,
so the number of available q is exactly the product of genuine cell counts. -/
theorem cofactor_card_eq {w D:ℝ} (hw:1<w) (hgap:w^(-20:ℝ)≤w-D*log w)
    {n:ℕ} (u:Word w D n) (hu:StrictAnti u):
    (cofactorChoices u).card=∏j,(actualBin w (repr u j) (upper w D (u j))).card := by
  unfold cofactorChoices
  rw [Finset.card_image_of_injOn]
  · exact Fintype.card_piFinset _
  · intro f hf g hg he
    have hf':(∀j,(f j).Prime)∧StrictAnti f:=tuple_prime_strictAnti hw (repr u)
      (fun j=>upper w D (u j)) (fun i j hij=>separated hw hgap (hu hij)) hf
    have hg':(∀j,(g j).Prime)∧StrictAnti g:=tuple_prime_strictAnti hw (repr u)
      (fun j=>upper w D (u j)) (fun i j hij=>separated hw hgap (hu hij)) hg
    let F:=Finset.univ.image f
    let G:=Finset.univ.image g
    have hF:primeProduct F=∏j,f j:=by
      unfold primeProduct F
      rw [Finset.prod_image]
      exact hf'.2.injective.injOn
    have hG:primeProduct G=∏j,g j:=by
      unfold primeProduct G
      rw [Finset.prod_image]
      exact hg'.2.injective.injOn
    have hFG:F=G:=prime_product_inj (fun p hp=>by
      obtain ⟨j,_,rfl⟩:=mem_image.mp hp
      exact hf'.1 j) (fun p hp=>by
      obtain ⟨j,_,rfl⟩:=mem_image.mp hp
      exact hg'.1 j) (hF.trans (he.trans hG.symm))
    funext j
    have hfj:f j∈F:=mem_image_of_mem f (mem_univ _)
    rw [hFG] at hfj
    obtain ⟨k,_,hk⟩:=mem_image.mp hfj
    have hfj':f j∈actualBin w (repr u j) (upper w D (u j)):=Fintype.mem_piFinset.mp hf j
    have hgk:g k∈actualBin w (repr u k) (upper w D (u k)):=Fintype.mem_piFinset.mp hg k
    have hjk:j=k:=by
      by_contra hne
      have hsep:upper w D (u j)≤repr u k∨upper w D (u k)≤repr u j:=by
        rcases lt_or_gt_of_ne hne with h|h
        · exact Or.inr (separated hw hgap (hu h))
        · exact Or.inl (separated hw hgap (hu h))
      exact Finset.disjoint_left.mp (actualBin_disjoint hsep) hfj' (hk ▸ hgk)
    subst k
    exact hk.symm

/-- The exact product of original cell width ratios is at most
exp(n ξ). This is the actual mesh's Q_+/Q_- bound in (1949). -/
theorem cofactor_endpoint_ratio {w D:ℝ} (hw:1<w) (hgap:w^(-20:ℝ)≤w-D*log w)
    {n:ℕ} (u:Word w D n):
    upperProduct u ≤ exp ((n:ℝ)*w^(-20:ℝ))*lowerProduct u := by
  have hw0:=zero_lt_one.trans hw
  have hv:=log_pos hw
  have hpt:∀j:Fin n,w^(upper w D (u j))≤exp (w^(-20:ℝ))*w^(repr u j):=by
    intro j
    rw [rpow_def_of_pos hw0 (upper w D (u j)),rpow_def_of_pos hw0 (repr u j),←exp_add]
    apply exp_le_exp.mpr
    have hh: (upper w D (u j)-repr u j)*log w≤w^(-20:ℝ):=(cells_fit hw hgap (u j)).2.2.2.1
    nlinarith only [hh]
  calc
    _≤∏j,exp (w^(-20:ℝ))*w^(repr u j):=Finset.prod_le_prod₀ (fun _ _=>by positivity) (fun j _=>hpt j)
    _=(∏_j:Fin n,exp (w^(-20:ℝ)))*lowerProduct u:=by rw [Finset.prod_mul_distrib];rfl
    _=_:=by rw [prod_const,card_univ,Fintype.card_fin,←exp_nat_mul]

/-- Uniform actual per-cell prime count on the original thin mesh.
PNT plus each lower/upper endpoint relation yields upperEdge·w^-23. -/
theorem actual_cell_count {δ:ℝ} (hδ:0<δ):
    ∀ᶠ w:ℝ in atTop,∀a b:ℝ,w^δ≤a→a≤b→
      w^(-20:ℝ)/2≤(b-a)*log w→(b-a)*log w≤w^(-20:ℝ)→
      b*log w≤w→w^b*w^(-23:ℝ)≤((actualBin w a b).card:ℝ) :=by
  filter_upwards [actual_cell_relative hδ (A:=1) (by norm_num),
    eventually_ge_atTop (4:ℝ),eventually_ge_atTop (exp 1)] with w hp hw4 hwe
  intro a b hD hab hmin hmax hend
  have hw:1<w:=by linarith
  have hw0:=zero_lt_one.trans hw
  have ha0:0<a:=(rpow_pos_of_pos hw0 _).trans_le hD
  have hvol:=cell_reference_min hw ha0 hab hmin hend
  have herr:=hp a b hD hab hmin hend
  have hL:0≤log b-log a:=(by positivity : 0≤w^(-21:ℝ)/2).trans hvol
  have hinv:w^(-1:ℝ)≤1/2:=by
    rw [Real.rpow_neg_one]
    simpa only [one_div] using inv_anti₀ (show (0:ℝ)<2 by norm_num) (show (2:ℝ)≤w by linarith)
  have hm:w^(-21:ℝ)/4≤harmonicMass w false true a b:=by
    have hx:=mul_le_mul_of_nonneg_right hinv hL
    nlinarith only [hvol,(abs_le.mp herr).1,hx]
  let P:=actualBin w a b
  have hmass:harmonicMass w false true a b≤(P.card:ℝ)/(w^a):=by
    rw [←actualBin_mass]
    calc
      _≤∑p∈P,1/(w^a):=sum_le_sum (fun p hp=>
        one_div_le_one_div_of_le (rpow_pos_of_pos hw0 _) ((actual_bin_mem hw a b p).mp hp).2.1.le)
      _=_:=by simp only [sum_const,nsmul_eq_mul,div_eq_mul_inv,one_mul]
  have hcard:w^a*(w^(-21:ℝ)/4)≤(P.card:ℝ):=by
    have hh:w^(-21:ℝ)/4≤(P.card:ℝ)/(w^a):=hm.trans hmass
    simpa only [mul_comm] using (le_div_iff₀ (rpow_pos_of_pos hw0 _)).mp hh
  have hupper:w^b≤w*w^a:=by
    calc
      _≤exp (w^(-20:ℝ))*w^a:=by
        rw [rpow_def_of_pos hw0 b,rpow_def_of_pos hw0 a,←exp_add]
        apply exp_le_exp.mpr
        nlinarith only [hmax]
      _≤exp 1*w^a:=mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (rpow_le_one_of_one_le_of_nonpos hw.le (by norm_num))) (rpow_pos_of_pos hw0 _).le
      _≤_:=mul_le_mul_of_nonneg_right hwe (rpow_pos_of_pos hw0 _).le
  have hW:w^(-22:ℝ)≤w^(-21:ℝ)/4:=by
    have he:w^(-22:ℝ)=w^(-21:ℝ)*w⁻¹:=by rw [←rpow_neg_one,←rpow_add hw0];norm_num
    rw [he,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hw4) (rpow_pos_of_pos hw0 _).le
  calc
    _≤(w*w^a)*w^(-23:ℝ):=mul_le_mul_of_nonneg_right hupper (rpow_pos_of_pos hw0 _).le
    _=w^a*w^(-22:ℝ):=by
      rw [show (w*w^a)*w^(-23:ℝ)=w^a*(w*w^(-23:ℝ)) by ring]
      congr 1
      conv_lhs=>lhs;rw [←rpow_one w]
      rw [←rpow_add hw0]
      norm_num
    _≤w^a*(w^(-21:ℝ)/4):=mul_le_mul_of_nonneg_left hW (rpow_pos_of_pos hw0 _).le
    _≤_:=hcard

/-- The original (1949) cofactor population, exact product counting and
uniform relative endpoint ratio for all short actual distinct label words.
The lower constant 2323 is deliberately generous. -/
theorem actual_cofactor_geometry {δ:ℝ} (hδ:0<δ) (hδ1:δ<1):
    ∀ᶠ w:ℝ in atTop,∀n:ℕ,n≤⌈100*log w⌉₊ →
      ∀u:Word w (w^δ) n,StrictAnti u →
      upperProduct u≤exp ((n:ℝ)*w^(-20:ℝ))*lowerProduct u ∧
      upperProduct u*exp (-2323*(log w)^2)≤((cofactorChoices u).card:ℝ) ∧
      ∀q∈cofactorChoices u,lowerProduct u≤(q:ℝ)∧(q:ℝ)≤upperProduct u :=by
  filter_upwards [actual_cell_count hδ,gap_eventually hδ1,eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually_ge_atTop (1:ℝ)] with w hp hgap hw hv1
  intro n hn u hu
  have hw0:=zero_lt_one.trans hw
  have hv:=log_pos hw
  have hN:(n:ℝ)≤101*log w:=by
    have hn':(n:ℝ)≤(⌈100*log w⌉₊:ℝ):=by exact_mod_cast hn
    have hh:=Nat.ceil_lt_add_one (show 0≤100*log w by positivity)
    linarith
  refine ⟨cofactor_endpoint_ratio hw hgap u,?_,fun q hq=>cofactor_bounds hw u hq⟩
  have hcount:∀j:Fin n,w^(upper w (w^δ) (u j))*w^(-23:ℝ)≤
      ((actualBin w (repr u j) (upper w (w^δ) (u j))).card:ℝ):=by
    intro j
    obtain ⟨ha,hab,hmin,hmax,hend⟩:=cells_fit hw hgap (u j)
    exact hp _ _ ha hab hmin hmax hend
  have he: exp (-2323*(log w)^2)≤(w^(-23:ℝ))^n:=by
    rw [rpow_def_of_pos hw0,←exp_nat_mul]
    apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hN hv.le]
  calc
    _≤upperProduct u*(w^(-23:ℝ))^n:=mul_le_mul_of_nonneg_left he (by unfold upperProduct;positivity)
    _=∏j,w^(upper w (w^δ) (u j))*w^(-23:ℝ):=by
      rw [Finset.prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
      rfl
    _≤∏j,((actualBin w (repr u j) (upper w (w^δ) (u j))).card:ℝ):=
      Finset.prod_le_prod₀ (fun _ _=>by positivity) (fun j _=>hcount j)
    _=_:=by rw [cofactor_card_eq hw hgap u hu,Nat.cast_prod]

end
end DotJac20261227.Eq1949CofactorProducts
