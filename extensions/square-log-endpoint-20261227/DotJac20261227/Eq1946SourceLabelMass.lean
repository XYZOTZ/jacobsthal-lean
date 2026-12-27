import DotJac20261227.Eq1946ActualCombined

/-! Charge the excluded genuine prime divisors of H, convert the actual
literal event to harmonic measure, and aggregate over actual finite labels.
The prime denominator is the original shrinking bin, not a model cardinality. -/
namespace DotJac20261227.Eq1946SourceLabelMass
open Finset Filter
open OAI.Erdos970.ErdosInversePrimeBin OAI.Erdos970.ErdosVarianceSmallModel
open DotJac20261227.Eq1962SparsePrimeBin DotJac20261227.Eq1946SmallMovingScales
open DotJac20261227.Eq1946SmallPrimeBridgeDraft DotJac20261227.Eq1946SmallPrimeBad
open DotJac20261227.Eq1946EffectiveSource DotJac20261227.Eq1946SmallActualHarmonic
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 5000000

/-- Uniform actual exceptional-divisor event and genuine bin lower bound.
There can be at most one excluded prime; its fraction is o(w^-150). -/
theorem excluded_bin_ratio (ε : ℝ) (hε : 0<ε) :
    ∃ R0 : ℝ, 2≤R0 ∧ ∀ᶠ v : ℝ in atTop, ∀ (R η : ℝ) (H : ℕ),
      R0≤R → xi v/3≤η → η≤1 → 0<H → (H:ℝ)≤R*(Z v)^10 →
      Real.exp v/(10^5*v^2)≤Real.log R →
      ((primeBin R η).card:ℝ)>0 ∧
      (((primeBin R η).filter (fun p=>¬H.Coprime p)).card:ℝ)/((primeBin R η).card:ℝ)≤ε/(Real.exp v)^150 := by
  obtain ⟨R0,hR0,hbin⟩ := prime_bin_lower
  refine ⟨R0,hR0,?_⟩
  have hE : ∀ᶠ v : ℝ in atTop, 40000000*v^3≤Real.exp v := by
    have h := (Real.isLittleO_pow_exp_atTop (n:=3)).bound (by norm_num : (0:ℝ)<1/40000000)
    filter_upwards [h,eventually_ge_atTop (0:ℝ)] with v h hv
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show 0≤v^3 by positivity),abs_of_nonneg (Real.exp_pos _).le] at h
    linarith
  filter_upwards [hE,hbin,eventually_ge_atTop (max 26000000 (max 1 (24/ε)))] with v hE hbin hv
  intro R η H hR hη hη1 hH hHhi hRlog
  have hv260 : 26000000≤v := (le_max_left _ _).trans hv
  have hv1 : 1≤v := (le_max_left _ _).trans ((le_max_right _ _).trans hv)
  have hv0 : 0<v := by linarith
  have hvC : 24/ε≤v := (le_max_right _ _).trans ((le_max_right _ _).trans hv)
  have hR2 : 2≤R := hR0.trans hR
  have hRp : 0<R := by linarith
  have hR1 : 1<R := by linarith
  have hlog : 0<Real.log R := Real.log_pos hR1
  have hηp : 0<η := (moving_width_log v η hv0.le hη).1
  have hηbase : 1/(4*(Real.exp v)^20)≤η := by
    refine le_trans ?_ hη
    unfold xi
    rw [div_div]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    linarith only [show 0<(Real.exp v)^20 by positivity]
  have hbin' := hbin R η hR hηp hη1 (by norm_num at hRlog ⊢;exact hRlog) hηbase
  have hRlogv : 400*v≤Real.log R := by
    refine le_trans ?_ hRlog
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [hE]
  have hZ := actual_logZ_bound (Real.exp v) v R (Z v) (Real.exp_pos _) hv0
    (by unfold Z;rw [Real.log_exp]) hRlog (hv260.trans (le_self_pow₀ hv1 (by norm_num)))
  have hZlog : 0<Real.log (Z v) := by unfold Z;rw [Real.log_exp]; positivity
  have hZlt : (Z v)^10<R := by
    apply (Real.log_lt_log_iff (by unfold Z;positivity) hRp).mp
    rw [Real.log_pow]
    norm_num
    linarith only [hZ,hZlog]
  have hHlt : (H:ℝ)<R^2 := hHhi.trans_lt (by rw [pow_two];exact mul_lt_mul_of_pos_left hZlt hRp)
  have hbinP : ∀p∈primeBin R η,p.Prime ∧ R<(p:ℝ) := fun p hp=>⟨((mem_primeBin hRp.le hηp.le p).mp hp).1,((mem_primeBin hRp.le hηp.le p).mp hp).2.1⟩
  have hcard1 := excluded_prime_card_one (primeBin R η) H R hRp hH hHlt hbinP
  let L:=Real.log R
  let E:=Real.exp (L/2)
  have hEp : 0<E := Real.exp_pos _
  have hLE : L≤2*E := by linarith [Real.add_one_le_exp (L/2)]
  have hEE : E*E=R := by unfold E L;rw [←Real.exp_add,show Real.log R/2+Real.log R/2=Real.log R by ring,Real.exp_log hRp]
  have hRdiv : E/2≤R/L := by
    apply (le_div_iff₀ hlog).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hLE hEp.le,hEE]
  have hElarge : (Real.exp v)^200≤E := by
    unfold E L
    rw [←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    norm_num
    linarith only [hRlogv]
  have hηmul : 1/3≤η*(Real.exp v)^20 := by
    have hh : 1/(3*(Real.exp v)^20)≤η := by
      unfold xi at hη
      rwa [div_div,mul_comm] at hη
    have hm := (div_le_iff₀ (show 0<3*(Real.exp v)^20 by positivity)).mp hh
    nlinarith only [hm]
  have hcard : (Real.exp v)^180/24≤((primeBin R η).card:ℝ) := by
    have hlow : η*(Real.exp v)^200/8≤((primeBin R η).card:ℝ) := by
      have hEbound : (Real.exp v)^200≤2*(R/L) := by linarith only [hElarge,hRdiv]
      have hh := mul_le_mul_of_nonneg_left hEbound hηp.le
      have hbinL : (1/4:ℝ)*(η*(R/L))≤((primeBin R η).card:ℝ) := by simpa only [←mul_div_assoc,L] using hbin'
      nlinarith only [hbinL,hh]
    have hpow := mul_le_mul_of_nonneg_right hηmul (show 0≤(Real.exp v)^180 by positivity)
    rw [show (Real.exp v)^200=(Real.exp v)^20*(Real.exp v)^180 by rw [←pow_add]] at hlow
    nlinarith only [hpow,hlow]
  have hcpos : 0<((primeBin R η).card:ℝ) := (by positivity : 0<(Real.exp v)^180/24).trans_le hcard
  refine ⟨hcpos,?_⟩
  have hmul : 24≤ε*(Real.exp v)^30 := by
    have hvw : v≤Real.exp v := by linarith [Real.add_one_le_exp v]
    have hh := (div_le_iff₀ hε).mp (hvC.trans (hvw.trans (le_self_pow₀ (Real.one_le_exp hv0.le) (by norm_num : (30:ℕ)≠0))))
    simpa only [mul_comm] using hh
  have hnum : (((primeBin R η).filter (fun p=>¬H.Coprime p)).card:ℝ)≤1 := by exact_mod_cast hcard1
  calc
    _ ≤ 1/(((primeBin R η).card:ℝ)) := div_le_div_of_nonneg_right hnum hcpos.le
    _ ≤ 1/((Real.exp v)^180/24) := one_div_le_one_div_of_le (by positivity) hcard
    _ ≤ ε/(Real.exp v)^150 := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [show (Real.exp v)^180=(Real.exp v)^30*(Real.exp v)^150 by rw [←pow_add]]
      nlinarith only [mul_le_mul_of_nonneg_right hmul (show 0≤(Real.exp v)^150 by positivity)]

/-- The actual excluded divisors and genuine good-prime bad-event set may
be united without dropping either. This bound uses true reciprocal masses. -/
theorem full_bin_harmonic (P B E : Finset ℕ) (hB : B⊆P) (hE : E⊆P)
    (R η σ τ : ℝ) (hR : 0<R) (hη : 0≤η) (hσ : 0≤σ) (hτ : 0≤τ)
    (hbin : ∀p∈P,R<(p:ℝ) ∧ (p:ℝ)≤(1+η)*R)
    (hbad : (B.card:ℝ)/(P.card:ℝ)≤σ) (hexc : (E.card:ℝ)/(P.card:ℝ)≤τ) :
    ∑p∈B∪E,1/(p:ℝ)≤(1+η)*(σ+τ)*(∑p∈P,1/(p:ℝ)) := by
  classical
  have hUnion : ((B∪E).card:ℝ)/(P.card:ℝ)≤σ+τ := by
    calc
      _ ≤ ((B.card:ℝ)+(E.card:ℝ))/(P.card:ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast card_union_le B E) (by positivity)
      _ = (B.card:ℝ)/(P.card:ℝ)+(E.card:ℝ)/(P.card:ℝ) := add_div _ _ _
      _ ≤ _ := add_le_add hbad hexc
  exact harmonic_bad_from_ratio P (B∪E) (union_subset hB hE) R η (σ+τ) hR hη (by positivity) hbin hUnion

/-- Real finite rational labels of each q. A single actual prime p may
fail more than one label, but its reciprocal weight is counted once in
the union; the complete q-weight remains rather than being replaced by
a cardinality. -/
theorem label_harmonic_union {I : Type*} [DecidableEq I] (P Q : Finset ℕ)
    (L : ℕ→Finset I) (B : ℕ→I→Finset ℕ) (σ M : ℝ) (hσ : 0≤σ) (_hM : 0≤M)
    (hL : ∀q∈Q,((L q).card:ℝ)≤M) (hB : ∀q∈Q,∀i∈L q,
      ∑p∈B q i,1/(p:ℝ)≤σ*(∑p∈P,1/(p:ℝ))) :
    ∑q∈Q,(1/(q:ℝ))*(∑p∈(L q).biUnion (B q),1/(p:ℝ))≤
      M*σ*(∑p∈P,1/(p:ℝ))*(∑q∈Q,1/(q:ℝ)) := by
  classical
  have hUnion (A : Finset I) (B' : I→Finset ℕ) : ∑p∈A.biUnion B',1/(p:ℝ)≤∑i∈A,∑p∈B' i,1/(p:ℝ) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert i A hi ih =>
      rw [biUnion_insert,sum_insert hi]
      have he := Finset.sum_union_inter (s₁:=B' i) (s₂:=A.biUnion B') (f:=fun p=>1/(p:ℝ))
      have hn : 0≤∑p∈B' i ∩ A.biUnion B',1/(p:ℝ) := by positivity
      linarith only [he,hn,ih]
  have hU (q : ℕ) (hq : q∈Q) : ∑p∈(L q).biUnion (B q),1/(p:ℝ)≤M*σ*(∑p∈P,1/(p:ℝ)) := by
    calc
      _ ≤ ∑i∈L q,∑p∈B q i,1/(p:ℝ) := hUnion (L q) (B q)
      _ ≤ ∑i∈L q,σ*(∑p∈P,1/(p:ℝ)) := sum_le_sum (hB q hq)
      _ = ((L q).card:ℝ)*(σ*(∑p∈P,1/(p:ℝ))) := by simp
      _ ≤ M*(σ*(∑p∈P,1/(p:ℝ))) := mul_le_mul_of_nonneg_right (hL q hq) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑q∈Q,(1/(q:ℝ))*(M*σ*(∑p∈P,1/(p:ℝ))) := sum_le_sum (fun q hq=>mul_le_mul_of_nonneg_left (hU q hq) (by positivity))
    _ = _ := by rw [←Finset.sum_mul];ring

/-- Pure finite contradiction underlying common qualified scheme selection.
The actual good scheme witness is a subfamily, not a probability model. -/
theorem common_scheme_contradiction (P B : Finset ℕ) (S : Finset ℕ)
    (w : ℝ) (hw : 0<w) (hP : 0<P.card)
    (hBig : (B.card:ℝ)>(P.card:ℝ)/w^90)
    (hCommon : (S.card:ℝ)≥(B.card:ℝ)/(2*w^60))
    (hRare : (S.card:ℝ)/(P.card:ℝ)≤1/(2*w^150)) : False := by
  have hp : 0<(P.card:ℝ) := by exact_mod_cast hP
  have hR := (div_le_iff₀ hp).mp hRare
  have hB := (div_lt_iff₀ (show 0<w^90 by positivity)).mp hBig
  have hC := (div_le_iff₀ (show 0<2*w^60 by positivity)).mp hCommon
  have hR' := (le_div_iff₀ (show 0<2*w^150 by positivity)).mp (by simpa only [div_mul_eq_mul_div,one_mul] using hR)
  have hm := mul_le_mul_of_nonneg_right hC (show 0≤w^90 by positivity)
  rw [mul_assoc,show 2*w^60*w^90=2*w^150 by rw [mul_assoc,←pow_add]] at hm
  nlinarith only [hB,hm,hR']

end
end DotJac20261227.Eq1946SourceLabelMass