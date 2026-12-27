import SignedPrimeCRT177
import DotJac20261227.BonferroniBudget177

/-! §175.1: actual fixed common-prime progression and all small-class
intersections, with the floor error at most one and two-sided Bonferroni. -/
open Finset
open scoped BigOperators
namespace DotJac20261227.Eq1941ActualCRT
noncomputable section
open JacobsthalQueue.SignedPrimeCRT177 DotJac20261227.Bonferroni177
open DotJac20261227.BonferroniBudget177

def prog (J d b : ℕ) : Finset ℕ := (range J).filter (fun n => n ≡ b [MOD d])

theorem card_bracket (J d b : ℕ) (hd : 0<d) :
    J/d ≤ (prog J d b).card ∧ (prog J d b).card ≤ J/d+1 := by
  classical
  constructor
  · rw [← card_range (J/d)]
    apply card_le_card_of_injOn (fun k : ℕ => k*d+(b%d))
    · intro k hk
      apply mem_filter.mpr
      constructor
      · apply mem_range.mpr
        change k*d+b%d<J
        have hl : (k+1)*d ≤ (J/d)*d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt (mem_range.mp hk))
        have hm := Nat.mod_lt b hd
        have hj := Nat.div_mul_le_self J d
        rw [Nat.add_mul,one_mul] at hl
        omega
      · change (k*d+b%d)%d=b%d
        simp [Nat.add_mod]
    · intro k hk t ht he
      change k*d+(b%d)=t*d+(b%d) at he
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_right_cancel he)
  · rw [← card_range (J/d+1)]
    apply card_le_card_of_injOn (fun n : ℕ => n/d)
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hn).1).le))
    · intro n hn m hm he
      have hb : n%d=m%d := (mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm
      have h1:=Nat.mod_add_div n d
      have h2:=Nat.mod_add_div m d
      change n/d=m/d at he
      rw [hb,he] at h1
      omega

theorem progression_error (J d b : ℕ) (hd : 0<d) :
    |((prog J d b).card:ℝ)-(J:ℝ)/d| ≤ 1 := by
  obtain ⟨h1,h2⟩ := card_bracket J d b hd
  have h3 := Nat.div_mul_le_self J d
  have h4 : J ≤ (J/d+1)*d := by
    have h := Nat.mod_add_div J d
    have hm := Nat.mod_lt J hd
    rw [Nat.add_mul,one_mul]
    rw [Nat.mul_comm (J/d) d]
    omega
  have ht1 : ((J/d:ℕ):ℝ) ≤ ((prog J d b).card:ℝ) := by exact_mod_cast h1
  have ht2 : ((prog J d b).card:ℝ) ≤ ((J/d:ℕ):ℝ) + 1 := by exact_mod_cast h2
  have ht3 : ((J/d:ℕ):ℝ) * d ≤ (J:ℝ) := by exact_mod_cast h3
  have ht4 : (J:ℝ) ≤ (((J/d:ℕ):ℝ)+1)*d := by exact_mod_cast h4
  have hdr : 0<(d:ℝ) := by exact_mod_cast hd
  have hl := (le_div_iff₀ hdr).mpr ht3
  have hu := (div_le_iff₀ hdr).mpr ht4
  rw [abs_le]
  constructor <;> linarith

theorem actual_intersections (J Q r : ℕ) (hQ : 0<Q) (D : Finset ℕ)
    (hD : ∀ t ∈ D,t.Prime) (hc : ∀ t ∈ D,Q.Coprime t) (a : ℕ→ℕ) :
    |intersectionMass (prog J Q r) (fun _ => 1) (fun t n => n≡a t [MOD t]) D -
      (J:ℝ)/Q * (∏ t∈D,(t:ℝ)⁻¹)| ≤ 1 := by
  classical
  obtain ⟨b,hb⟩ := crt_class D hD Q r a hQ hc
  have heq : (prog J Q r).filter (fun n => ∀ t∈D, n≡a t [MOD t]) =
      prog J (Q*∏ t∈D,t) b := by
    ext n
    simp only [prog,Finset.mem_filter,hb]
    tauto
  have hsum : intersectionMass (prog J Q r) (fun _ => 1) (fun t n => n≡a t [MOD t]) D =
      ((prog J (Q*∏ t∈D,t) b).card:ℝ) := by
    unfold intersectionMass
    calc
      _ = ∑n∈(prog J Q r).filter (fun n=>∀t∈D,n≡a t [MOD t]),(1:ℝ) := by
        rw [Finset.sum_filter]
        apply sum_congr rfl
        intro n _
        split_ifs <;> rfl
      _ = _ := by rw [heq]; simp
  have hd : 0<Q*∏t∈D,t := Nat.mul_pos hQ (prod_pos (fun t ht => (hD t ht).pos))
  rw [hsum,Finset.prod_inv_distrib]
  convert progression_error J (Q*∏t∈D,t) b hd using 1; push_cast; ring

/-- Actual survival is bracketed on both sides by the true main term
and the same single next-order model mass plus row error. -/
theorem two_sided {I Ω : Type*} [DecidableEq I] [DecidableEq Ω]
    (S : Finset I) (U : Finset Ω) (μ : Ω→ℝ) (E : I→Ω→Prop)
    (hμ : ∀ ω∈U,0≤μ ω) (β : I→ℝ) (L ε : ℝ) (hL : 0≤L) (hε : 0≤ε)
    (hβ : ∀ t∈S,0≤β t ∧ β t≤1) (k : ℕ)
    (hrow : ∀ D∈S.powerset,D.card≤2*k+1 →
      |intersectionMass U μ E D-L*(∏ t∈D,β t)|≤ε*L*(∏ t∈D,β t)) :
    |survivingMass S U μ E - L*(∏t∈S,(1-β t))| ≤
      ε*L*(∏t∈S,(1+β t)) + L*(∑D∈S.powersetCard (2*k+1),∏t∈D,β t) := by
  have lower := actual_lower S U μ E hμ β L ε hL hε hβ k hrow
  have hm := lowerUpper S S.powerset (fun D ↦ modelWeight S D β) modelEvent (model_nonneg S β hβ) k
  have hg := boundingGap S S.powerset (fun D ↦ modelWeight S D β) modelEvent k
  rw [model_order_eq] at hg
  rw [model_survival] at hm
  have hupper := (lowerUpper S U μ E hμ k).2
  have herr := polynomial_error S U μ E β L ε hL hε (fun t ht => (hβ t ht).1)
    (2*k) (fun D hD hc => hrow D hD (by omega))
  rw [← model_poly_eq] at herr
  let p := sievePolynomial S S.powerset (fun D ↦ modelWeight S D β) modelEvent (2*k)
  have hp : p ≤ (∏t∈S,(1-β t)) + (∑D∈S.powersetCard (2*k+1),∏t∈D,β t) := by
    dsimp [p]
    linarith only [hm.1,hg]
  have hprod := mul_le_mul_of_nonneg_left hp hL
  change |sievePolynomial S U μ E (2*k)-L*p|≤_ at herr
  rw [mul_add] at hprod
  rw [abs_le]
  constructor <;> linarith only [lower,hupper,(abs_le.mp herr).2,hprod]

/-- Applied to actual integer rows. The displayed premises are numeric
size budgets only (no equidistribution / column conditional counts). -/
theorem actual_sieve (J Q r : ℕ) (hQ : 0<Q) (S : Finset ℕ)
    (hS : ∀ t∈S,t.Prime) (hc : ∀ t∈S,Q.Coprime t) (a : ℕ→ℕ)
    (ε T : ℝ) (he : 0≤ε) (hT : 0<T) (k : ℕ)
    (hsize : ∀ D∈S.powerset,D.card≤2*k+1 →
      1 ≤ ε*((J:ℝ)/Q)*(∏t∈D,(t:ℝ)⁻¹)) :
    |survivingMass S (prog J Q r) (fun _ => 1) (fun t n => n≡a t [MOD t]) -
      ((J:ℝ)/Q)*(∏t∈S,(1-(t:ℝ)⁻¹))| ≤
      ε*((J:ℝ)/Q)*(∏t∈S,(1+(t:ℝ)⁻¹)) + ((J:ℝ)/Q)*Real.exp (T*(∑t∈S,(t:ℝ)⁻¹))/T^(2*k+1) := by
  classical
  let β := fun t : ℕ => (t:ℝ)⁻¹
  have hh (t : ℕ) (ht : t∈S) : 0≤β t ∧ β t≤1 := by
    have h : (1:ℝ) ≤ t := by exact_mod_cast (hS t ht).one_le
    exact ⟨inv_nonneg.mpr (by positivity),inv_le_one_of_one_le₀ h⟩
  have hbound := two_sided S (prog J Q r) (fun _ => 1) (fun t n => n≡a t [MOD t])
    (fun _ _ => by norm_num) β ((J:ℝ)/Q) ε (by positivity) he hh k (fun D hD hk =>
       (actual_intersections J Q r hQ D (fun t ht => hS t (mem_powerset.mp hD ht))
         (fun t ht => hc t (mem_powerset.mp hD ht)) a).trans (hsize D hD hk))
  have htail := next_order_tilt S β (fun t ht => (hh t ht).1) (2*k+1) T hT
  change _ ≤ _ + _ at hbound
  apply hbound.trans
  apply add_le_add (le_refl _)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left htail (by positivity)

end
end DotJac20261227.Eq1941ActualCRT
#print axioms DotJac20261227.Eq1941ActualCRT.progression_error
#print axioms DotJac20261227.Eq1941ActualCRT.actual_intersections
#print axioms DotJac20261227.Eq1941ActualCRT.actual_sieve