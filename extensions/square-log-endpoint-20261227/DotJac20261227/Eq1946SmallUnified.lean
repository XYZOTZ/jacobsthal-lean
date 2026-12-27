import DotJac20261227.Eq1946SmallFullLaw
import DotJac20261227.Eq1946SmallScale

/-! Unified actual joint event comparison from finite signed m + complete
period k0 + uniform p-unit sample, at the actual manuscript log scales.
The arithmetic scale assumptions are explicit; no main-term joint
probability or bad-event estimate is a premise. -/
namespace DotJac20261227.Eq1946SmallUnified
open Finset
open DotJac20261227.Eq1946SmallRealRows DotJac20261227.Eq1946SmallMeasure
open DotJac20261227.Eq1946SmallBudget DotJac20261227.Eq1946SmallFullLaw
open DotJac20261227.Eq1946SmallScale
open scoped BigOperators Classical
noncomputable section

def independentPart (B S : Finset ℕ) (P : Finset ℤ) : ℝ :=
  (∏ t∈B,(t:ℝ)⁻¹)*(∏ t∈S,(1-actualDensity P t))

theorem class_card_le_prime (P : Finset ℤ) (t : ℕ) (ht : t.Prime) :
    (P.image (fun j:ℤ=>(j:ZMod t))).card≤t := by
  let _ : NeZero t := ⟨ht.ne_zero⟩
  calc
    _ = (DotJac20261227.Eq1946SmallAffine.forbidden (0:ZMod t) 0 1 1 P).card :=
      (DotJac20261227.Eq1946SmallAffine.forbidden_card _ _ _ _ _).symm
    _ ≤ (range t).card := card_le_card (DotJac20261227.Eq1946SmallAffine.forbidden_subset _ _ _ _ _)
    _ = _ := card_range _

/-- Full relative event law for the real finite measure. Its only
height-dependent inputs are the explicit scalar logarithmic inequalities
from the §176.4 geometry. The number of forbidden positions is at most two.
Big prescribed classes may be split across T0/T1 arbitrarily. -/
theorem actual_joint_relative {U : Type*} [DecidableEq U]
    (choices : Finset U) (hchoices : choices.Nonempty)
    (J H : ℕ) (hJ : 0<J) (hH : 0<H) (A : ℤ)
    (B1 S1 : Finset ℕ) (hB1 : ∀ t∈B1,t.Prime) (hS1 : ∀ t∈S1,t.Prime)
    (hBS1 : Disjoint B1 S1) (hBH : Disjoint B1 H.primeFactors)
    (hSH : Disjoint S1 H.primeFactors)
    (beta1 : ∀t:ℕ,ZMod t) (u1 : U→∀t:ℕ,(ZMod t)ˣ) (h1 : ∀t:ℕ,(ZMod t)ˣ)
    (j1 : ℕ→ℤ) (P : Finset ℤ) (hP : P.card≤2)
    (N : ℕ) (hN : 0<N) (hSN : ∀ t∈S1,t≤N)
    (v D C : ℝ) (hD : 1≤D) (hC : 0≤C) (hv : 10000*(C+1)≤v)
    (hNv : (N:ℝ)≤Real.exp v)
    (k : ℕ) (hklo : v^2≤k) (hkhi : ((2*k+1:ℕ):ℝ)≤4*v^2)
    (hJscale : D*v^5-21*v≤Real.log J)
    (hHscale : Real.log H≤Real.log J+C*v)
    (hQscale : Real.log (∏ t∈B1,(t:ℝ))≤C*D*v^3)
    (T0 B0 S0 : Finset ℕ) (hT0 : ∀t∈T0,t.Prime)
    (hBT0 : B0⊆T0) (hST0 : S0⊆T0) (hBS0 : Disjoint B0 S0)
    (beta0 : ∀t:ℕ,ZMod t) (p0 : U→ℕ→∀t:ℕ,(ZMod t)ˣ) (j0 : ℕ→ℤ) :
    |(∑ a∈choices,∑ n∈actualEvent J H A B1 S1 beta1 (u1 a) h1 j1 P,
       ((H:ℝ)/((J:ℝ)*H.totient))*
       (((actualKEvent T0 B0 S0 beta0 (p0 a n) j0 P).card:ℝ)/(∏ t∈T0,(t:ℝ))))/
         (choices.card:ℝ) - independentPart B1 S1 P * independentPart B0 S0 P| ≤
      Real.exp (-1000*v)*(independentPart B1 S1 P * independentPart B0 S0 P) := by
  let Q := ∏ t∈B1,t
  let P1 := ∏ t∈S1,(1-actualDensity P t)
  let R : U→Finset ℕ := fun a=>actualEvent J H A B1 S1 beta1 (u1 a) h1 j1 P
  let ε := Real.exp (-1000*v)
  have hQ : 0<Q := prod_pos (fun t ht=>(hB1 t ht).pos)
  have hv1 : 1≤v := by linarith
  have hv2 : 2000≤v := by linarith
  have hQlog : Real.log Q≤C*D*v^3 := by
    dsimp [Q]
    push_cast
    exact hQscale
  have hNlog : Real.log N≤v := by
    rw [←Real.log_exp v]
    exact Real.log_le_log (by exact_mod_cast hN) hNv
  have hfloor := floor_from_scale H J Q N hH hJ hQ hN v D C hD hC hv k hkhi
      hJscale hHscale hQlog hNlog
  have hfloor' : (2:ℝ)^H.primeFactors.card*(N:ℝ)^(2*k+1) ≤
      Real.exp (-2000*v)*((J:ℝ)*(H.totient:ℝ)/((H:ℝ)*(∏ t∈B1,(t:ℝ)))) := by
    simpa only [Q,Nat.cast_prod] using hfloor
  have hcount (a : U) (_ha : a∈choices) :
      |((R a).card:ℝ)-((J:ℝ)*(H.totient:ℝ)/((H:ℝ)*Q))*P1|≤
      ε*(((J:ℝ)*(H.totient:ℝ)/((H:ℝ)*Q))*P1) := by
    by_cases hz : ∃t∈S1,(P.image (fun j:ℤ=>(j:ZMod t))).card=t
    · have hz0 : R a=∅ := actual_event_zero J H A B1 S1 hS1 beta1 (u1 a) h1 j1 P hz
      obtain ⟨t,ht,hc⟩ := hz
      have hv0 : P1=0 := by
        apply prod_eq_zero ht
        unfold actualDensity
        rw [hc,div_self (by exact_mod_cast (hS1 t ht).ne_zero),sub_self]
      simp [hz0,hv0]
    · have hz' (t : ℕ) (ht : t∈S1) : (P.image (fun j:ℤ=>(j:ZMod t))).card<t := by
        have hle := class_card_le_prime P t (hS1 t ht)
        have hn : (P.image (fun j:ℤ=>(j:ZMod t))).card≠t := fun he=>hz ⟨t,ht,he⟩
        omega
      have h := actual_event_relative J H hH A B1 S1 hB1 hS1 hBS1 hBH hSH
        beta1 (u1 a) h1 j1 P hP hz' N hN hSN v hv1 hNv k (quadratic_order v hv2 k hklo) hfloor'
      simpa only [R,Q,P1,ε,Nat.cast_prod] using h
  have hfull := full_conditional_joint choices hchoices J H Q hJ hH hQ R P1 ε
    (Real.exp_nonneg _) hcount T0 B0 S0 hT0 hBT0 hST0 hBS0 beta0 p0 j0 P
  have hRef1 : P1/(Q:ℝ)=independentPart B1 S1 P := by
    unfold P1 Q independentPart
    push_cast
    rw [div_eq_mul_inv,Finset.prod_inv_distrib]
    ring
  have hRef0 : kReference T0 B0 S0 P=independentPart B0 S0 P :=
    kReference_independent T0 B0 S0 hT0 hBT0 hST0 hBS0 P
  rw [hRef1,hRef0] at hfull
  exact hfull

end
end DotJac20261227.Eq1946SmallUnified

