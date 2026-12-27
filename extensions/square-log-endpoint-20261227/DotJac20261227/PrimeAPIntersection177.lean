import DotJac20261227.FixedHalfPlaneEq1963Sum
import DotJac20261227.Bonferroni177
import SignedPrimeCRT177

namespace DotJac20261227.PrimeAPIntersection177
open Finset Filter
open scoped BigOperators Topology Classical
open OAI.Erdos970.Erdos970Dependency.SiegelWalfisz
open JacobsthalQueue.SignedPrimeCRT177

noncomputable section

/-- This is the real-endpoint sample in the actual §177.3 prime segment,
restricted to one already permitted base unit class. -/
def primeSample (X h : ℝ) (Q r : ℕ) : Finset ℕ :=
  (range (⌊X⌋₊+1)).filter
    (fun p : ℕ ↦ X-h < (p:ℝ) ∧ p.Prime ∧ p≡r [MOD Q])

def forbiddenEvent (a : ℕ→ℕ) (t p : ℕ) : Prop := p≡a t [MOD t]

def jointMod (Q : ℕ) (D : Finset ℕ) : ℕ := Q*(∏ t∈D,t)

theorem jointMod_pos (Q : ℕ) (hQ : 0<Q) (D : Finset ℕ)
    (hD : ∀ t∈D, t.Prime) : 0<jointMod Q D := by
  unfold jointMod
  exact Nat.mul_pos hQ (Finset.prod_pos fun t ht ↦ (hD t ht).pos)

theorem coprime_congruent {a b m : ℕ} (h : a≡b [MOD m])
    (hb : b.Coprime m) : a.Coprime m := by
  change Nat.gcd a m = 1
  change Nat.gcd b m = 1 at hb
  have hrec (n : ℕ) : Nat.gcd n m=Nat.gcd (n%m) m := by rw [Nat.gcd_comm n m,Nat.gcd_rec]
  calc
    Nat.gcd a m = Nat.gcd (a%m) m := hrec a
    _ = Nat.gcd (b%m) m := by rw [show a%m=b%m from h]
    _ = Nat.gcd b m := (hrec b).symm
    _ = 1 := hb

/-- Reuse the prior independently certified actual CRT class, but now
prove that it is a UNIT class, essential for invoking Eq1963. -/
theorem crt_unit_class (D : Finset ℕ) (Q r : ℕ) (a : ℕ→ℕ)
    (hD : ∀ t∈D,t.Prime) (hQ : 0<Q) (hc : ∀ t∈D,Q.Coprime t)
    (hr : r.Coprime Q) (ha : ∀ t∈D,(a t).Coprime t) :
    ∃ b : ℕ, b.Coprime (jointMod Q D) ∧
      ∀ n : ℕ, n≡b [MOD jointMod Q D] ↔
        n≡r [MOD Q] ∧ ∀ t∈D,n≡a t [MOD t] := by
  obtain ⟨b,hb⟩ := crt_class D hD Q r a hQ hc
  have hb0 := (hb b).mp (Nat.ModEq.refl b)
  have hbQ : b.Coprime Q := coprime_congruent hb0.1 hr
  have hbD : b.Coprime (∏ t∈D,t) :=
    Nat.coprime_prod_right_iff.mpr (fun t ht ↦ coprime_congruent (hb0.2 t ht) (ha t ht))
  exact ⟨b,hbQ.mul_right hbD,hb⟩

theorem prime_totient_product (D : Finset ℕ) (hD : ∀ t∈D,t.Prime) :
    (∏ t∈D,t).totient=∏ t∈D,(t-1) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert p D hp ih =>
      have hp' := hD p (by simp)
      have hD' : ∀ t∈D,t.Prime := fun t ht ↦ hD t (by simp [ht])
      have hc : p.Coprime (∏ t∈D,t) :=
        Nat.coprime_prod_right_iff.mpr (fun t ht ↦
          hp'.coprime_iff_not_dvd.mpr (fun hd ↦ hp
            (((Nat.prime_dvd_prime_iff_eq hp' (hD' t ht)).mp hd).symm ▸ ht)))
      rw [prod_insert hp,prod_insert hp,Nat.totient_mul hc,Nat.totient_prime hp',ih hD']

theorem joint_totient (D : Finset ℕ) (Q : ℕ) (hD : ∀ t∈D,t.Prime)
    (hc : ∀ t∈D,Q.Coprime t) :
    (jointMod Q D).totient = Q.totient*(∏ t∈D,(t-1)) := by
  unfold jointMod
  rw [Nat.totient_mul (Nat.coprime_prod_right_iff.mpr hc),prime_totient_product D hD]

theorem real_inv_mul (x y : ℝ) : (x*y)⁻¹=x⁻¹*y⁻¹ := by
  by_cases hx : x=0
  · simp [hx]
  by_cases hy : y=0
  · simp [hy]
  field_simp [hx,hy]

/-- The exact Euler product factor appearing in (A27), with no
approximated densities or interchangeable nonunit residue classes. -/
def hitDensity (D : Finset ℕ) : ℝ :=
  ∏ t∈D, ((t:ℝ)-1)⁻¹

theorem joint_main (D : Finset ℕ) (Q : ℕ) (h : ℝ)
    (hD : ∀ t∈D,t.Prime) (hc : ∀ t∈D,Q.Coprime t) :
    h/((jointMod Q D).totient:ℝ) = (h/(Q.totient:ℝ))*hitDensity D := by
  rw [joint_totient D Q hD hc,Nat.cast_mul,Nat.cast_prod,div_eq_mul_inv,div_eq_mul_inv,real_inv_mul]
  unfold hitDensity
  have he : (∏ t∈D, ((t-1:ℕ):ℝ))⁻¹ = ∏ t∈D, ((t:ℝ)-1)⁻¹ := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert p D hp ih =>
        rw [prod_insert hp,prod_insert hp,real_inv_mul,Nat.cast_sub ((hD p (by simp)).one_lt.le)]
        rw [ih (fun t ht ↦ hD t (by simp [ht])) (fun t ht ↦ hc t (by simp [ht]))]
        ring
  rw [he]
  ring

/-- Exact actual real-endpoint intersection mass equals the AP log weight
from the accepted Eq1963 theorem. The CRT proof is inherited from the
old certified module; this new lemma aligns both true sample definitions. -/
theorem real_intersection_AP (D : Finset ℕ) (Q r : ℕ) (a : ℕ→ℕ) (X h : ℝ)
    (hD : ∀ t∈D,t.Prime) (hQ : 0<Q) (hc : ∀ t∈D,Q.Coprime t)
    (hr : r.Coprime Q) (ha : ∀ t∈D,(a t).Coprime t) :
    let _ : NeZero (jointMod Q D) := ⟨(jointMod_pos Q hQ D hD).ne'⟩
    ∃ b : ℕ, IsUnit (b:ZMod (jointMod Q D)) ∧
      Bonferroni177.intersectionMass (primeSample X h Q r) (fun p ↦ Real.log p)
        (forbiddenEvent a) D =
      primeIntervalLogWeight (b:ZMod (jointMod Q D)) X h := by
  classical
  let _ : NeZero (jointMod Q D) := ⟨(jointMod_pos Q hQ D hD).ne'⟩
  obtain ⟨b,hb,hcrt⟩ := crt_unit_class D Q r a hD hQ hc hr ha
  refine ⟨b,(ZMod.isUnit_iff_coprime b (jointMod Q D)).mpr hb,?_⟩
  unfold Bonferroni177.intersectionMass
  rw [←sum_filter]
  unfold primeSample primeIntervalLogWeight
  congr 1
  ext p
  simp only [mem_filter]
  have hcast : (p:ZMod (jointMod Q D))=(b:ZMod (jointMod Q D)) ↔
      p≡b [MOD jointMod Q D] := by
    rw [ZMod.natCast_eq_natCast_iff]
  rw [hcast,hcrt]
  simp only [forbiddenEvent]
  tauto

/-- Eq1963 instantiated for actual growing CRT intersections, with exact
relative main density. The only remaining hypotheses in this theorem are
the concrete scale inequalities on the actual modulus and interval. -/
theorem uniform_actual_intersection {α₂ α₃ C A : ℝ}
    (hα : α₂<α₃) (hα₃ : 0<α₃) (hC : 0<C) (hA : 0<A) :
    ∀ᶠ w : ℝ in atTop, ∀ (D : Finset ℕ) (Q r : ℕ) (a : ℕ→ℕ) (X h : ℝ),
      (∀ t∈D,t.Prime) → 0<Q → (∀ t∈D,Q.Coprime t) →
      r.Coprime Q → (∀ t∈D,(a t).Coprime t) →
      1≤X → 0<h → h≤X → Real.log w*w^α₃≤Real.log X →
      Real.log X≤2*w → Real.log ((jointMod Q D:ℝ)*X/h)≤C*Real.log w*w^α₂ →
      |Bonferroni177.intersectionMass (primeSample X h Q r) (fun p ↦ Real.log p)
        (forbiddenEvent a) D / ((h/(Q.totient:ℝ))*hitDensity D)-1|≤w^(-A) := by
  filter_upwards [fixedPlane_eq1963_actual_sum hα hα₃ hC hA] with w hw
  intro D Q r a X h hD hQ hc hr ha hX hh hhX hlow hhigh hscale
  let _ : NeZero (jointMod Q D) := ⟨(jointMod_pos Q hQ D hD).ne'⟩
  obtain ⟨b,hb,he⟩ := real_intersection_AP D Q r a X h hD hQ hc hr ha
  rw [he,←joint_main D Q h hD hc]
  exact hw (jointMod Q D) (b:ZMod (jointMod Q D)) hb X h hX hh hhX hlow hhigh hscale

#print axioms crt_unit_class
#print axioms prime_totient_product
#print axioms joint_main
#print axioms real_intersection_AP
#print axioms uniform_actual_intersection

end
end DotJac20261227.PrimeAPIntersection177
