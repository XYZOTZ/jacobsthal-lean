import DotJac20261227.Eq1946SmallAffine

/-! Actual signed m interval and genuine T1 tests for §176.4.
The integer m=A+n may be negative. No probability model is used in
the identification of its sample set. -/
namespace DotJac20261227.Eq1946SmallRealRows
open Finset DotJac20261227.Eq1946SmallRows DotJac20261227.Eq1946SmallJoint
open DotJac20261227.Eq1946SmallAffine DotJac20261227.Eq1941ActualCRT
open DotJac20261227.Bonferroni177 JacobsthalQueue.SignedPrimeCRT177
open scoped Classical BigOperators
noncomputable section

def shiftedZero (A : ℤ) (t : ℕ) : ℕ := ((-A : ℤ):ZMod t).val

theorem shiftedZero_lt (A : ℤ) (t : ℕ) (ht : 0<t) :
    shiftedZero A t<t := by
  let _ : NeZero t := ⟨ht.ne'⟩
  exact ZMod.val_lt _

theorem shiftedZero_dvd (A : ℤ) (t n : ℕ) (ht : 0<t) :
    n%t=shiftedZero A t ↔ (t:ℤ)∣A+(n:ℤ) := by
  let _ : NeZero t := ⟨ht.ne'⟩
  unfold shiftedZero
  rw [←ZMod.val_natCast,(ZMod.val_injective t).eq_iff,
      ←ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  constructor
  · intro hn
    rw [hn]
    ring
  · intro hn
    linear_combination hn

theorem actual_coprime (A : ℤ) (n H : ℕ) (hH : 0<H) :
    (A+(n:ℤ)).natAbs.Coprime H ↔ ∀ t∈H.primeFactors,n%t≠shiftedZero A t := by
  constructor
  · intro hc t ht he
    have hpt := Nat.prime_of_mem_primeFactors ht
    have hd1 := Nat.dvd_of_mem_primeFactors ht
    have hd2 := Int.natCast_dvd.mp ((shiftedZero_dvd A t n hpt.pos).mp he)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨t,hpt,hd2,hd1⟩) hc
  · intro h
    by_contra hnc
    obtain ⟨t,hpt,hd1,hd2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    exact h t (hpt.mem_primeFactors hd2 hH.ne')
      ((shiftedZero_dvd A t n hpt.pos).mpr (Int.natCast_dvd.mpr hd1))

def actualEvent (J H : ℕ) (A : ℤ) (B S : Finset ℕ)
    (beta : ∀ t:ℕ,ZMod t) (u h : ∀ t:ℕ,(ZMod t)ˣ)
    (j : ℕ→ℤ) (P : Finset ℤ) : Finset ℕ :=
  (range J).filter (fun n =>
    (A+(n:ℤ)).natAbs.Coprime H ∧
    (∀ t∈B, (u t:ZMod t)*((A:ZMod t)+(n:ZMod t)+(h t:ZMod t)*(j t:ZMod t))=beta t) ∧
    (∀ t∈S,∀ i∈P,(u t:ZMod t)*((A:ZMod t)+(n:ZMod t)+(h t:ZMod t)*(i:ZMod t))≠beta t))

def actualForbidden (A : ℤ) (beta : ∀ t:ℕ,ZMod t) (u h : ∀ t:ℕ,(ZMod t)ˣ)
    (P : Finset ℤ) (t : ℕ) : Finset ℕ :=
  forbidden (A:ZMod t) (beta t) (u t) (h t) P

def actualDensity (P : Finset ℤ) (t : ℕ) : ℝ :=
  ((P.image (fun j:ℤ=>(j:ZMod t))).card:ℝ)/t

theorem density_identity (A : ℤ) (beta : ∀ t:ℕ,ZMod t) (u h : ∀ t:ℕ,(ZMod t)ˣ)
    (P : Finset ℤ) (t : ℕ) (ht : t.Prime) :
    density (actualForbidden A beta u h P) t=actualDensity P t := by
  let _ : NeZero t := ⟨ht.ne_zero⟩
  unfold density actualForbidden actualDensity
  rw [forbidden_card]

/-- Every genuine T1 test is precisely represented by the actual integer
row counted by the sieve. CRT over the big fixed tests produces exactly one
common residue. The selected p-unit choices are arbitrary and no assumption
of independent m residues is introduced. -/
theorem actual_event_rows (J H : ℕ) (hH : 0<H) (A : ℤ) (B S : Finset ℕ)
    (hB : ∀ t∈B,t.Prime) (hS : ∀ t∈S,t.Prime)
    (beta : ∀ t:ℕ,ZMod t) (u h : ∀ t:ℕ,(ZMod t)ˣ)
    (j : ℕ→ℤ) (P : Finset ℤ) :
    ∃ r : ℕ,
     actualEvent J H A B S beta u h j P =
       (avoiding J (∏ t∈B,t) r ∅ (actualForbidden A beta u h P)
          H.primeFactors (shiftedZero A)).filter
          (fun n=>∀ t∈S,n%t∉actualForbidden A beta u h P t) := by
  let a : ℕ→ℕ := fun t=>affine (A:ZMod t) (beta t) (u t) (h t) (j t:ZMod t)
  obtain ⟨r,hr⟩ := crt_class B hB 1 0 a (by norm_num) (by simp)
  simp only [one_mul] at hr
  refine ⟨r,?_⟩
  have hbig (n : ℕ) :
      n≡r [MOD ∏ t∈B,t] ↔
      ∀ t∈B,(u t:ZMod t)*((A:ZMod t)+(n:ZMod t)+(h t:ZMod t)*(j t:ZMod t))=beta t := by
    rw [hr]
    have ho : n≡0 [MOD 1] := by simp [Nat.ModEq,Nat.mod_one]
    rw [and_iff_right ho]
    constructor
    · intro hn t ht
      let _ : NeZero t := ⟨(hB t ht).ne_zero⟩
      apply (test_iff (A:ZMod t) (beta t) (u t) (h t) n (j t)).mpr
      have hh := hn t ht
      change n%t=(a t)%t at hh
      rwa [Nat.mod_eq_of_lt (affine_lt _ _ _ _ _)] at hh
    · intro hn t ht
      let _ : NeZero t := ⟨(hB t ht).ne_zero⟩
      have hh := (test_iff (A:ZMod t) (beta t) (u t) (h t) n (j t)).mp (hn t ht)
      change n%t=(a t)%t
      rw [Nat.mod_eq_of_lt (affine_lt _ _ _ _ _)]
      exact hh
  have hsmall (n : ℕ) :
      (∀ t∈S,n%t∉actualForbidden A beta u h P t) ↔
      ∀ t∈S,∀ i∈P,(u t:ZMod t)*((A:ZMod t)+(n:ZMod t)+(h t:ZMod t)*(i:ZMod t))≠beta t := by
    constructor
    · intro hn t ht i hi he
      let _ : NeZero t := ⟨(hS t ht).ne_zero⟩
      exact hn t ht ((forbidden_mem_iff _ _ _ _ _ _).mpr ⟨i,hi,he⟩)
    · intro hn t ht he
      let _ : NeZero t := ⟨(hS t ht).ne_zero⟩
      obtain ⟨i,hi,hh⟩ := (forbidden_mem_iff _ _ _ _ _ _).mp he
      exact hn t ht i hi hh
  ext n
  simp only [actualEvent,avoiding,rows,prog,mem_filter,hbig,←actual_coprime A n H hH,
    hsmall,notMem_empty]
  tauto

/-- The actual joint event count equals the survival-weighted row measure,
with exact indicators for small-position avoidance and large prescribed
classes. The row can subsequently be estimated by actual_joint_sieve. -/
theorem actual_event_mass (J H : ℕ) (hH : 0<H) (A : ℤ) (B S : Finset ℕ)
    (hB : ∀ t∈B,t.Prime) (hS : ∀ t∈S,t.Prime)
    (beta : ∀ t:ℕ,ZMod t) (u h : ∀ t:ℕ,(ZMod t)ˣ)
    (j : ℕ→ℤ) (P : Finset ℤ) :
    ∃ r : ℕ, ((actualEvent J H A B S beta u h j P).card:ℝ) =
      survivingMass S
        (avoiding J (∏ t∈B,t) r ∅ (actualForbidden A beta u h P)
          H.primeFactors (shiftedZero A)) (fun _=>1)
          (fun t n=>n%t∈actualForbidden A beta u h P t) := by
  obtain ⟨r,hr⟩ := actual_event_rows J H hH A B S hB hS beta u h j P
  refine ⟨r,?_⟩
  rw [hr]
  unfold survivingMass
  have he :
      ∀ n : ℕ, (hitSet S (fun t n=>n%t∈actualForbidden A beta u h P t) n).card=0 ↔
        ∀ t∈S,n%t∉actualForbidden A beta u h P t := by
    intro n
    rw [card_eq_zero]
    simp [hitSet,filter_eq_empty_iff]
  let U := avoiding J (∏ t∈B,t) r ∅ (actualForbidden A beta u h P)
    H.primeFactors (shiftedZero A)
  let pred := fun n=>∀ t∈S,n%t∉actualForbidden A beta u h P t
  have hs : (∑ n∈U.filter pred,(1:ℝ))=((U.filter pred).card:ℝ) := by simp
  change ((U.filter pred).card:ℝ)=_
  rw [←hs,sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hp : ∀ t∈S,n%t∉actualForbidden A beta u h P t
  · rw [ite_eq_left hp,ite_eq_left ((he n).mpr hp)]
  · rw [ite_eq_right hp,ite_eq_right (mt (he n).mp hp)]

end
end DotJac20261227.Eq1946SmallRealRows



