import DotJac20261227.DayRates230
import DotJac20261227.DayCanonicalExactLowRoot1917

open Real Finset Filter JacobsthalQueue.FinalBridge226
open scoped BigOperators Topology
namespace DotJac20261227.DayCanonicalRetention230
open DotJac20261227.DayRates230 DotJac20261227.MorningBetaMesh170
open DotJac20261227.OddPrimeProduct177
noncomputable section
open Classical

/-- Exact discrete testing tree (1919)–(1920). The state is
(path, radius, previous beta, rate sum, parity). The step stores no
numerical oracle; it is exactly the larger-parent / strict odd retention
and first truncation rule. -/
inductive Walk (P:Finset ℕ) (β c:ℕ→ℝ) (R B g A v:ℝ) (h:ℕ) (e₀:Bool) :
    List ℕ → ℝ → ℝ → ℝ → Bool → Prop where
  | root : Walk P β c R B g A v h e₀ [] R B 0 e₀
  | step {I:List ℕ} {r b C:ℝ} {e:Bool} {p:ℕ} :
      Walk P β c R B g A v h e₀ I r b C e →
      I.length<h → ¬(r≤10*v ∧ C<g+2*A) →
      p∈P → (∀ t∈I,p<t) → (e=true ∨ 3*β p<r) →
      Walk P β c R B g A v h e₀ (I++[p]) (r-β p) (β p) (C+c p) (!e)

/-- Current last beta is at least every remaining allowable beta;
proved from actual ordering, not imposed as an extra keep condition. -/
theorem available_beta {P:Finset ℕ} {β c:ℕ→ℝ} {R B g A v:ℝ} {h:ℕ} {e₀:Bool}
    (hmono:Monotone β) (hB:∀p∈P,β p≤B) {I:List ℕ} {r b C:ℝ} {e:Bool}
    (path:Walk P β c R B g A v h e₀ I r b C e) :
    ∀p∈P,(∀t∈I,p<t)→β p≤b := by
  induction path with
  | root => intro p hp _; exact hB p hp
  | @step I r b C e q hpath hm ht hq hord hkeep ih =>
    intro p _ hlt
    have hh:p<q:=hlt q (by simp)
    exact hmono hh.le

theorem walk_fields {P:Finset ℕ} {β c:ℕ→ℝ} {R B g A v:ℝ} {h:ℕ} {e₀:Bool}
    (hmono:Monotone β) (hB:∀p∈P,β p≤B) (hc:∀p∈P,0≤c p)
    (hbadm:if e₀ then 2*B≤R else B≤R)
    {I:List ℕ} {r b C:ℝ} {e:Bool}
    (path:Walk P β c R B g A v h e₀ I r b C e) :
    I.length≤h ∧ (∀p∈I,p∈P) ∧ I.Nodup ∧
      r=R-(I.map β).sum ∧ C=(I.map c).sum ∧ 0≤C ∧
      (if e then 2*b≤r else b≤r) := by
  induction path with
  | root => simp [hbadm]
  | @step I r b C e p hpath hn ht hp hord hkeep ih =>
    obtain ⟨hlen,hmem,hnodup,hr,hC,hC0,hbd⟩:=ih
    have hβ:=available_beta hmono hB hpath p hp hord
    have hpn : p∉I:=fun hh=>lt_irrefl p (hord p hh)
    refine ⟨by simp;omega,?_,?_,?_,?_,add_nonneg hC0 (hc p hp),?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with hi|hi
      · exact hmem q hi
      · simpa using (List.mem_singleton.mp hi) ▸ hp
    · exact List.nodup_append.mpr ⟨hnodup,by simp,by
        intro a ha b hb
        have he:=List.mem_singleton.mp hb
        subst b
        exact fun he=>hpn (he ▸ ha)⟩
    · simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero]
      linarith only [hr]
    · simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero,hC]
    · cases e
      · have hh : 2*β p≤r-β p:=by
          rcases hkeep with hfalse|hstrict
          · contradiction
          · linarith only [hstrict]
        exact hh
      · have hbd' : 2*b≤r:=hbd
        have hh : β p≤r-β p:=by linarith only [hβ,hbd']
        exact hh

theorem sum_error_bound (P:Finset ℕ) (β x:ℕ→ℝ) (ε:ℝ)
    (_hε:0≤ε) (hclose:∀p∈P,|β p-x p|≤ε) (I:List ℕ)
    (hI:∀p∈I,p∈P) :
    (I.map x).sum≤(I.map β).sum+I.length*ε := by
  induction I with
  | nil => simp
  | cons p I ih =>
    have htail:=ih (fun q hq=>hI q (List.mem_cons_of_mem _ hq))
    have hp:=hI p (by simp)
    have hh: x p≤β p+ε:=by linarith only [(abs_le.mp (hclose p hp)).1]
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [htail,hh]

theorem list_prod_pos (P:Finset ℕ) (d:ℕ→ℝ) (hd:∀p∈P,0<d p)
    (I:List ℕ) (hI:∀p∈I,p∈P):
    0<(I.map d).prod := by
  induction I with
  | nil => simp
  | cons p I ih =>
    simp only [List.map_cons,List.prod_cons]
    exact mul_pos (hd p (hI p (by simp))) (ih (fun q hq=>hI q (List.mem_cons_of_mem _ hq)))

theorem list_log_prod (P:Finset ℕ) (d:ℕ→ℝ) (hd:∀p∈P,0<d p)
    (I:List ℕ) (hI:∀p∈I,p∈P):
    log ((I.map d).prod)=(I.map (fun p=>log (d p))).sum := by
  induction I with
  | nil => simp
  | cons p I ih =>
    have hp:=hI p (by simp)
    have htail:∀q∈I,q∈P:=fun q hq=>hI q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    rw [log_mul (hd p hp).ne' (list_prod_pos P d hd I htail).ne',ih htail]

theorem log_product_rates (P:Finset ℕ) (x c d:ℕ→ℝ) (v:ℝ)
    (hd:∀p∈P,0<d p)
    (hlog:∀p∈P,log (d p)=v*(x p-c p)) (I:List ℕ)
    (hI:∀p∈I,p∈P):
    log ((I.map d).prod)=v*((I.map x).sum-(I.map c).sum) := by
  rw [list_log_prod P d hd I hI]
  induction I with
  | nil => simp
  | cons p I ih =>
    have hp:=hI p (by simp)
    have htail:∀q∈I,q∈P:=fun q hq=>hI q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons,List.sum_cons]
    rw [hlog p hp,ih htail]
    ring

/-- Pure scalar skeleton of (1921) applied to the exact Walk.
Uniform Mertens error at most 1/v² for at most 9v steps gives total
log-radius error ≤1. At a retained step the truncation rule forces one
of the two source inequalities, including the previously passed layer. -/
theorem retained_product_bound {P:Finset ℕ} {β x c d:ℕ→ℝ}
    {R B g A v J:ℝ} {h:ℕ} {e₀:Bool}
    (hv:10≤v) (hA:2≤A) (hAv:A≤v) (hg:g≤(3/2:ℝ)*v)
    (hh:(h:ℝ)≤9*v) (hJ:0<J) (hJlog:R-g-1≤log J/v)
    (hmono:Monotone β) (hB:∀p∈P,β p≤B) (hc:∀p∈P,0≤c p)
    (hd:∀p∈P,0<d p) (hβ0:∀p∈P,0≤β p) (hx:∀p∈P,0≤x p)
    (hβ:∀p∈P,|β p-x p|≤1/v^2)
    (hlog:∀p∈P,log (d p)=v*(x p-c p))
    (hbadm:if e₀ then 2*B≤R else B≤R)
    {I:List ℕ} {r b C:ℝ} {e:Bool} {p:ℕ}
    (path:Walk P β c R B g A v h e₀ I r b C e)
    (hlen:I.length<h) (hnot:¬(r≤10*v∧C<g+2*A))
    (hp:p∈P) (hord:∀t∈I,p<t) (hkeep:e=true∨3*β p<r) :
    ((I++[p]).map d).prod≤J*exp (-(v*(A/2+(2:ℝ)/5*x p))) := by
  have hv0:0<v:=by linarith
  have hnew:=Walk.step path hlen hnot hp hord hkeep
  obtain ⟨_,_,_,_,_,hC0,hadm⟩:=
    walk_fields hmono hB hc hbadm path
  obtain ⟨hn,hm,_,hr,hC,hcost,hchild⟩:=
    walk_fields hmono hB hc hbadm hnew
  let I' := I++[p]
  let r' := r-β p
  let C' := C+c p
  have hβavail:=available_beta hmono hB path p hp hord
  have hβone : 1/v^2≤1 := by
    apply (div_le_iff₀ (sq_pos_of_pos hv0)).mpr
    nlinarith only [hv]
  have hnear: x p-1≤β p:=by linarith only [(abs_le.mp (hβ p hp)).1,hβone]
  have hrB:β p≤r':=by
    cases e
    · rcases hkeep with hfalse|hstrict
      · contradiction
      · change β p≤r-β p
        linarith only [hstrict,hβ0 p hp]
    · have hh : 2*b≤r:=hadm
      change β p≤r-β p
      linarith only [hh,hβavail]
  have hP : A/2+(2:ℝ)/5*x p≤r'-g+C'-2 := by
    by_cases hhi:10*v<r
    · have hr5 : 5*v<r':=by
        dsimp [r']
        cases e
        · rcases hkeep with hfalse|hstrict
          · contradiction
          · linarith only [hhi,hstrict,hv0]
        · have hadm' : 2*b≤r:=hadm
          linarith only [hhi,hadm',hβavail]
      change 0≤C' at hcost
      linarith only [hr5,hrB,hnear,hg,hcost,hAv,hv]
    · have hCb:g+2*A≤C:=by
        by_contra! hbad
        exact hnot ⟨le_of_not_gt hhi,hbad⟩
      have hc' : 0≤c p :=hc p hp
      dsimp [C']
      linarith only [hCb,hc',hrB,hnear,hA,hx p hp]
  have hε:0≤1/v^2:=by positivity
  have hsum:=sum_error_bound P β x (1/v^2) hε hβ I' hm
  have hnum:(I'.length:ℝ)≤9*v:=le_trans (by exact_mod_cast hn) hh
  have hnerr:(I'.length:ℝ)*(1/v^2)≤1:=by
    rw [mul_one_div]
    apply (div_le_iff₀ (sq_pos_of_pos hv0)).mpr
    nlinarith only [hnum,mul_le_mul_of_nonneg_right (show 9≤v by linarith) hv0.le]
  have hsum1:(I'.map x).sum≤(I'.map β).sum+1:=by linarith only [hsum,hnerr]
  have hdr:=list_prod_pos P d hd I' hm
  have hlogD:=log_product_rates P x c d v hd hlog I' hm
  have hrid:r'=R-(I'.map β).sum:=hr
  have hcId:C'=(I'.map c).sum:=hC
  have hlogQ : A/2+(2:ℝ)/5*x p≤log (J/(I'.map d).prod)/v := by
    rw [log_div hJ.ne' hdr.ne',sub_div,hlogD,mul_div_cancel_left₀ _ hv0.ne']
    linarith only [hJlog,hP,hrid,hcId,hsum1]
  have hexp:=exp_le_exp.mpr ((le_div_iff₀ hv0).mp hlogQ)
  rw [exp_log (div_pos hJ hdr)] at hexp
  have h1:= (le_div_iff₀ hdr).mp hexp
  have hE:=exp_pos ((A/2+(2:ℝ)/5*x p)*v)
  have hD := (le_div_iff₀ hE).mpr (by simpa only [mul_comm] using h1)
  change (I'.map d).prod≤J*exp (-(v*(A/2+(2:ℝ)/5*x p)))
  rw [exp_neg,←div_eq_mul_inv,mul_comm v]
  exact hD

#print axioms available_beta
#print axioms walk_fields
#print axioms sum_error_bound
#print axioms log_product_rates
#print axioms retained_product_bound
end
end DotJac20261227.DayCanonicalRetention230


