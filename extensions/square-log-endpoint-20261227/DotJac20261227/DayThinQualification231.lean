import DotJac20261227.DayThinGroupMass231
import DotJac20261227.DayThinActualRetention230
import DotJac20261227.DayBernoulli231
import DotJac20261227.Eq1946ActualSchemeFinite

open Real Filter Finset
open scoped Topology BigOperators
namespace DotJac20261227.DayThinQualification231
open DotJac20261227.DayThinRates230 DotJac20261227.DayThinActualRetention230
open DotJac20261227.DayThinGroupMass231 DotJac20261227.DayBernoulli231
noncomputable section
open Classical

def choices (w δ:ℝ):Finset (Fin (height w)×ℕ) :=
  (univ:Finset (Fin (height w))).product (testP w δ)

def selectionRate (w:ℝ) (a:Fin (height w)×ℕ) := (Δ w a.2)⁻¹
def groupValue (w:ℝ) (i:Fin (height w)) (z:ℤ) (a:Fin (height w)×ℕ) :=
  if a.1=i  ∧  ⌊log (x w a.2)⌋=z then Δ w a.2/(a.2:ℝ) else 0

/-- Each actual group in one layer has precisely its true prime
reciprocal mean, because θ=1/Δ. -/
theorem actual_group_expectation {w δ:ℝ}
    (hΔ:∀p∈testP w δ,0 < Δ w p) (i:Fin (height w)) (z:ℤ) :
    (∑a∈choices w δ,selectionRate w a*groupValue w i z a)=
      ∑p∈primeGroup w δ z,1/(p:ℝ) := by
  have hpoint : ∀a∈choices w δ,selectionRate w a*groupValue w i z a=
      if a.1=i  ∧  ⌊log (x w a.2)⌋=z then 1/(a.2:ℝ) else 0:=by
    intro a ha
    have hp:a.2∈testP w δ:=(mem_product.mp ha).2
    unfold selectionRate groupValue
    split
    · field_simp [(hΔ _ hp).ne']
    · simp
  rw [sum_congr rfl hpoint]
  change (∑ a∈((univ:Finset (Fin (height w))) ×ˢ testP w δ),if a.1=i ∧ ⌊log (x w a.2)⌋=z then 1/(a.2:ℝ) else 0)=_
  rw [sum_product]
  rw [Finset.sum_eq_single i]
  · simp only [true_and,primeGroup,sum_filter]
  · intro j hj hjne
    simp [hjne]
  · simp

/-- Markov's exponential estimate for one literal layer/group
qualification, with the actual moving Bernoulli universe. -/
theorem actual_group_failure {δ:ℝ} (hδ:0 < δ) (hδ1:δ < 1) :
    ∀ᶠ w:ℝ in atTop,∀ (i:Fin (height w)) (z:ℤ),
      ∑S∈(choices w δ).powerset.filter (fun S=>3 < ∑a∈S,groupValue w i z a),
        weight (choices w δ) (selectionRate w) S  ≤  exp (-(w^((1-δ)/2))) := by
  filter_upwards [actual_sampling_rates hδ hδ1,actual_group_mean hδ,
    eventually_gt_atTop (1:ℝ)] with w hrate hmean hw
  intro i z
  let P:=choices w δ
  let B:=w^((1-δ)/2)
  let X:=groupValue w i z
  have hw0:=zero_lt_one.trans hw
  have hB:0 < B:=rpow_pos_of_pos hw0 _
  have hΔ:∀p∈testP w δ,0 < Δ w p:=fun p hp=>zero_lt_one.trans (hrate p hp).2.2.2.2.2.1
  have hθ:∀a∈P,0 ≤ selectionRate w a  ∧  selectionRate w a ≤ 1:=by
    intro a ha
    have hp: a.2∈testP w δ:=(mem_product.mp ha).2
    have h:= (hrate a.2 hp).2.2.2.2.2.1
    unfold selectionRate
    exact ⟨inv_nonneg.mpr (hΔ _ hp).le,inv_le_one_of_one_le₀ h.le⟩
  have hX:∀a∈P,0 ≤ X a ∧ B*X a ≤ 1:=by
    intro a ha
    have hp:a.2∈testP w δ:=(mem_product.mp ha).2
    unfold X groupValue
    split
    · refine ⟨div_nonneg (hΔ _ hp).le (Nat.cast_nonneg _),?_⟩
      have hh:Δ w a.2/(a.2:ℝ) ≤ exp (-((1-δ)/2)*log w):=(hrate a.2 hp).2.2.2.2.2.2.2.1
      have he:B*exp (-((1-δ)/2)*log w)=1:=by
        unfold B
        rw [rpow_def_of_pos hw0,←exp_add,show log w*((1-δ)/2)+ -((1-δ)/2)*log w=0 by ring,exp_zero]
      exact (mul_le_mul_of_nonneg_left hh hB.le).trans_eq he
    · simp
  have hmean':(∑a∈P,selectionRate w a*X a) ≤ 11/10:=by
    rw [actual_group_expectation hΔ i z]
    exact hmean z
  have ht:=group_tail P (selectionRate w) X B hB hθ hX 3
  refine ht.trans (exp_le_exp.mpr ?_)
  have he1:0 ≤ exp 1-1:=by linarith [add_one_le_exp (1:ℝ)]
  have he2:exp 1 ≤ 11/4:=by linarith [exp_one_lt_d9]
  have hh : (exp 1-1)*(∑a∈P,selectionRate w a*X a) ≤ 2:=by
    have h1:=mul_le_mul_of_nonneg_left hmean' he1
    nlinarith only [h1,he2]
  nlinarith only [mul_le_mul_of_nonneg_right hh hB.le]

/-- Exact finite weighted union, including all moving layer/group
events without assuming independence among their failures. -/
theorem finite_bad_union {Ω J:Type*} [DecidableEq Ω] [DecidableEq J]
    (F:Finset Ω) (A:Finset J) (μ:Ω→ℝ) (b:Ω→J→Prop)
    (hμ:∀x∈F,0 ≤ μ x) :
    ∑x∈F.filter (fun x=>∃j∈A,b x j),μ x ≤ 
      ∑j∈A,∑x∈F.filter (fun x=>b x j),μ x := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro x hx
  by_cases h:∃j∈A,b x j
  · obtain ⟨j,hj,hb⟩:=h
    rw [ite_eq_left ⟨j,hj,hb⟩]
    have hh:=single_le_sum (f:=fun k=>if b x k then μ x else 0)
      (fun k hk=>by split  <;> simp_all) hj
    simpa only [ite_eq_left hb] using hh
  · rw [ite_eq_right h]
    exact sum_nonneg (fun j hj=>by split  <;> simp_all)

/-- Full source scheme qualification (1930).  All layers and all
integer floor-log groups are paid, including those below w. -/
theorem actual_qualification_failure {δ:ℝ} (hδ:0 < δ) (hδ1:δ < 1) :
    ∀ᶠ w:ℝ in atTop,
      ∑S∈(choices w δ).powerset.filter
        (fun S=>∃ (i:Fin (height w)) (z:ℤ),3 < ∑a∈S,groupValue w i z a),
        weight (choices w δ) (selectionRate w) S  ≤ 
          20*(log w)^2*exp (-(w^((1-δ)/2))) := by
  filter_upwards [actual_group_failure hδ hδ1,actual_sampling_rates hδ hδ1,
    eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop (10:ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (1:ℝ)] with w hf hrate hw hv hl
  let P:=choices w δ
  let A:Finset (Fin (height w)×ℤ):=(univ:Finset (Fin (height w))).product (Icc (-1:ℤ) (⌈log w⌉₊:ℤ))
  let b:=fun (S:Finset (Fin (height w)×ℕ)) (j:Fin (height w)×ℤ)=>3 < ∑a∈S,groupValue w j.1 j.2 a
  let W:=weight P (selectionRate w)
  have hθ:∀a∈P,0 ≤ selectionRate w a ∧ selectionRate w a ≤ 1:=by
    intro a ha
    have hh:1 < Δ w a.2:=(hrate _ (mem_product.mp ha).2).2.2.2.2.2.1
    unfold selectionRate
    exact ⟨inv_nonneg.mpr (zero_lt_one.trans hh).le,inv_le_one_of_one_le₀ hh.le⟩
  have hW:∀S∈P.powerset,0 ≤ W S:=fun S hS=>weight_nonneg P _ hθ (mem_powerset.mp hS)
  have hzValid (S:Finset (Fin (height w)×ℕ)) (hS:S∈P.powerset)
      (i:Fin (height w)) (z:ℤ) (hbad: b S (i,z)) :
      (i,z)∈A:=by
    have hex:∃a∈S,a.1=i ∧ ⌊log (x w a.2)⌋=z:=by
      by_contra! hn
      have hzero:∑a∈S,groupValue w i z a=0:=sum_eq_zero fun a ha=>by
        unfold groupValue
        rw [ite_eq_right (fun hh=>hn a ha hh.1 hh.2)]
      change 3 < ∑a∈S,groupValue w i z a at hbad
      rw [hzero] at hbad
      norm_num at hbad
    obtain ⟨a,ha,hei,hez⟩:=hex
    have hp:a.2∈testP w δ:=(mem_product.mp ((mem_powerset.mp hS) ha)).2
    have hbounds:=DotJac20261227.Eq1946ActualSchemeFinite.floor_logx_bounds hw hδ1.le a.2
      (hrate _ hp).2.1 (hrate _ hp).2.2.1
    change (-1:ℤ) ≤ ⌊log (x w a.2)⌋  ∧  ⌊log (x w a.2)⌋ ≤ (⌈log w⌉₊:ℤ) at hbounds
    rw [hez] at hbounds
    exact mem_product.mpr ⟨mem_univ _,mem_Icc.mpr hbounds⟩
  have heq : P.powerset.filter (fun S=>∃ (i:Fin (height w)) (z:ℤ),b S (i,z))=
      P.powerset.filter (fun S=>∃j∈A,b S j):=by
    ext S
    simp only [mem_filter]
    constructor
    · rintro ⟨hS,i,z,hb⟩
      exact ⟨hS,⟨i,z⟩,hzValid S hS i z hb,hb⟩
    · rintro ⟨hS,⟨i,z⟩,hj,hb⟩
      exact ⟨hS,i,z,hb⟩
  have hcard:(A.card:ℝ) ≤ 20*(log w)^2:=by
    change (((((univ:Finset (Fin (height w))) ×ˢ Icc (-1:ℤ) (⌈log w⌉₊:ℤ)).card):ℝ)) ≤ _
    rw [card_product,card_univ,Fintype.card_fin,Int.card_Icc]
    have hI : ((⌈log w⌉₊:ℤ)+1-(-1:ℤ)).toNat=⌈log w⌉₊+2:=by omega
    rw [hI]
    push_cast
    have hN: (height w:ℝ) ≤ 9*log w:=(A_bounds hv hl).2.2
    have hV:(⌈log w⌉₊:ℝ)+2 ≤ 2*log w:=by
      have hh:=Nat.ceil_lt_add_one (show 0 ≤ log w by linarith)
      linarith
    have h1:=mul_le_mul hN hV (by positivity) (by positivity)
    nlinarith only [h1,sq_nonneg (log w)]
  change (∑S∈P.powerset.filter (fun S=>∃ (i:Fin (height w)) (z:ℤ),b S (i,z)),W S) ≤ _
  rw [heq]
  calc
    _ ≤ ∑j∈A,∑S∈P.powerset.filter (fun S=>b S j),W S:=finite_bad_union P.powerset A W b hW
    _ ≤ ∑_j∈A,exp (-(w^((1-δ)/2))):=sum_le_sum fun j hj=>hf j.1 j.2
    _=(A.card:ℝ)*exp (-(w^((1-δ)/2))):=by simp
    _ ≤ _:=mul_le_mul_of_nonneg_right hcard (exp_pos _).le

#print axioms actual_group_expectation
#print axioms actual_group_failure
#print axioms finite_bad_union
#print axioms actual_qualification_failure
end
end DotJac20261227.DayThinQualification231
