import DotJac20261227.StopLiftClasses177
import DotJac20261227.PrimeSieveAsymptotic177
import DotJac20261227.StopWeightedM177

open Finset Filter
open scoped BigOperators Topology Classical
namespace DotJac20261227.StopActualMPrime177
open StoppedCongruence177 StopLiftClasses177 PrimeAPIntersection177
open PrimeNearFull177 Bonferroni177 OddPrimeProduct177 PrimeSieveAsymptotic177
open OAI.Erdos970.EulerWeightedLower
noncomputable section

/-- The actual prime choices for fixed signed cofactor c=q'm, satisfying
original integer (1966) and every original forbidden residue t<P. -/
def actualChoices (Q Y P : ℕ) (A c : ℤ) (a : ℕ→ℤ) (X h : ℝ) : Finset ℕ :=
  (primePopulation X h).filter fun p ↦ ∃ n : ℤ,
    admissibleN Q Y A c p n ∧ ∀ t : ℕ,t.Prime → t<P → (n:ZMod t)≠(a t:ZMod t)

def actualWeight (Q Y P : ℕ) (A c : ℤ) (a : ℕ→ℤ) (X h : ℝ) : ℝ :=
  ∑ p∈actualChoices Q Y P A c a X h,Real.log p

lemma actualWeight_nonneg (Q Y P : ℕ) (A c : ℤ) (a : ℕ→ℤ) (X h : ℝ) :
    0≤actualWeight Q Y P A c a X h := by
  apply sum_nonneg
  intro p hp
  exact Real.log_nonneg (by exact_mod_cast ((mem_filter.mp (mem_filter.mp hp).1).2.2).one_lt.le)

def classSurvivors (S : Finset ℕ) (a : ℕ→ℕ) (X h : ℝ) (Q b : ℕ) : Finset ℕ :=
  (primeSample X h Q b).filter fun p ↦ ∀ t∈S,¬forbiddenEvent a t p

lemma classSurvivors_weight (S : Finset ℕ) (a : ℕ→ℕ) (X h : ℝ) (Q b : ℕ) :
    survivingMass S (primeSample X h Q b) (fun p ↦ Real.log p) (forbiddenEvent a)=
      ∑ p∈classSurvivors S a X h Q b,Real.log p := by
  unfold survivingMass classSurvivors
  rw [sum_filter]
  apply sum_congr rfl
  intro p hp
  have he : (hitSet S (forbiddenEvent a) p).card=0 ↔ ∀ t∈S,¬forbiddenEvent a t p := by
    rw [card_eq_zero]
    simp [hitSet,filter_eq_empty_iff]
  by_cases h : (hitSet S (forbiddenEvent a) p).card=0
  · simp only [ite_eq_left h,ite_eq_left (he.mp h)]
  · simp only [ite_eq_right h,ite_eq_right (fun hn ↦ h (he.mpr hn))]

lemma classSurvivors_disjoint {S : Finset ℕ} {a : ℕ→ℕ} {X h : ℝ} {Q b b' : ℕ}
    (hb : b<Q) (hb' : b'<Q) (hneq : b≠b') :
    Disjoint (classSurvivors S a X h Q b) (classSurvivors S a X h Q b') := by
  apply disjoint_left.mpr
  intro p hp hp'
  have h1 := (mem_filter.mp (mem_filter.mp hp).1).2.2.2
  have h2 := (mem_filter.mp (mem_filter.mp hp').1).2.2.2
  have hmod := h1.symm.trans h2
  change b%Q=b'%Q at hmod
  rw [Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hb'] at hmod
  exact hneq hmod

/-- Actual prime unit for every smaller distinct prime. -/
lemma primeCast_unit {p t : ℕ} (hp : p.Prime) (ht : t.Prime) (hlt : t<p) :
    IsUnit (p:ZMod t) :=
  (ZMod.isUnit_iff_coprime p t).mpr ((Nat.coprime_primes hp ht).mpr hlt.ne')

/-- The actual per-m weighted prime lower. Only literal source-scale,
interval band, reduced unit and defining arithmetic properties of the
conforming/nonconforming prime sets appear. No lower count assumption. -/
theorem uniform_actualM_weight {α₂ α₃ C δ : ℝ}
    (hα₂ : 0≤α₂) (hα : α₂<α₃) (hC : 0<C) (hδ : 0<δ) (_hδ1 : δ≤1) :
    ∃ P₀ : ℝ, 2≤P₀ ∧ ∀ᶠ w : ℝ in atTop,
      ∀ (E F : Finset ℕ) (P Q Y d : ℕ) (A c : ℤ) (a : ℕ→ℤ) (X h : ℝ),
      P₀≤(P:ℝ) → 0<Q → IsUnit (A:ZMod Q) → IsUnit (c:ZMod Q) →
      (∀ t∈Q.primeFactors,IsUnit (c:ZMod t)) →
      (∀ t∈E,t.Prime ∧ t<P ∧ Q.Coprime t ∧ ((Q:ZMod t)*(a t:ZMod t)-(A:ZMod t))≠0) →
      (∀ t∈E,t∣d → (c:ZMod t)=0) → (∀ t∈E,¬t∣d → IsUnit (c:ZMod t)) →
      (∀ t∈F,t.Prime ∧ t<P ∧ Q.Coprime t ∧ IsUnit (c:ZMod t) ∧
        (Q:ZMod t)*(a t:ZMod t)-(A:ZMod t)=0) →
      (∀ t : ℕ,t.Prime → t<P → t∈Q.primeFactors ∨ t∈E ∨ t∈F) →
      1≤X → 0<h → h≤X → (P:ℝ)≤X-h →
      (∀ p∈primePopulation X h,(Q:ℤ)≤A+(p:ℤ)*c ∧ A+(p:ℤ)*c≤(Q:ℤ)*(Y:ℤ)) →
      Real.log w*w^α₃≤Real.log X → Real.log X≤2*w →
      Real.log (P:ℝ)≤Real.log w*w^(α₂+(α₃-α₂)/4) →
      Real.log ((Q*radical Q:ℕ):ℝ)+Real.log (X/h)≤C*Real.log w*w^(α₂+(α₃-α₂)/4) →
      (1-δ)*(h/(Q:ℝ))*paperWeight E d≤actualWeight Q Y P A c a X h := by
  obtain ⟨P₀,hP₀,hAP⟩ := uniform_prime_sieve_lower hα₂ hα hC hδ
  refine ⟨P₀,hP₀,?_⟩
  filter_upwards [hAP] with w hAP
  intro E F P Q Y d A c a X h hP hQ hA hc hcdiv hE hEzero hEunit hF hcover hX hh hhX hXP hband hlow hhigh hPscale hQscale
  let S := E.filter fun t ↦ ¬t∣d
  have hW : W S=paperWeight E d := by simp [W,β,paperWeight,S,one_div]
  by_cases h2 : 2∈S
  · have hzero : W S=0 := by
      unfold W
      exact prod_eq_zero h2 (by norm_num [β])
    rw [←hW,hzero,mul_zero]
    exact actualWeight_nonneg _ _ _ _ _ _ _ _
  have hSp : ∀ t∈S,t.Prime ∧ 3≤t ∧ t<P := by
    intro t ht
    have h := hE t (mem_filter.mp ht).1
    refine ⟨h.1,?_,h.2.1⟩
    have htwo := h.1.two_le
    have hne : t≠2 := fun hh ↦ h2 (hh ▸ ht)
    omega
  let M := Q*radical Q
  have hM : 0<M := Nat.mul_pos hQ (radical_pos Q)
  let _ : NeZero Q := ⟨hQ.ne'⟩
  obtain ⟨b,hb,hbu,n0,hbase⟩ := base_unit_exists Q A c hA hc
  let B := allowedClasses Q b n0 c a
  have hBratio : (B.card:ℝ)/(M.totient:ℝ)=1/(Q:ℝ) := allowedClasses_ratio hQ n0 c a hcdiv
  have hBunit (r : ℕ) (hr : r∈B) : r<M ∧ r.Coprime M := allowedClasses_unit hb hbu hr
  have hSC (t : ℕ) (ht : t∈S) : M.Coprime t := by
    have hQt := (hE t (mem_filter.mp ht).1).2.2.1
    exact hQt.mul_left (hQt.of_dvd_left (radical_dvd Q))
  have hchoose (t : ℕ) (ht : t∈S) : ∃ b : ℕ,b.Coprime t ∧ ∀ p : ℕ,
        (p:ZMod t)*(c:ZMod t)=(Q:ZMod t)*(a t:ZMod t)-(A:ZMod t) ↔ p≡b [MOD t] := by
    have hEt := hE t (mem_filter.mp ht).1
    let _ : Fact t.Prime := ⟨hEt.1⟩
    let _ : NeZero t := ⟨hEt.1.ne_zero⟩
    obtain ⟨r,hr,he⟩ := forbidden_prime_unit (t:=t) (c:ZMod t)
      ((Q:ZMod t)*(a t:ZMod t)-(A:ZMod t))
      (hEunit t (mem_filter.mp ht).1 (mem_filter.mp ht).2) (isUnit_iff_ne_zero.mpr hEt.2.2.2)
    exact ⟨r,(ZMod.isUnit_iff_coprime r t).mp hr,he⟩
  choose f hf using hchoose
  let f0 : ℕ→ℕ := fun t ↦ if ht : t∈S then f t ht else 0
  have hfu (t : ℕ) (ht : t∈S) : (f0 t).Coprime t := by simpa [f0,ht] using (hf t ht).1
  have hfe (t : ℕ) (ht : t∈S) (p : ℕ) :
      (p:ZMod t)*(c:ZMod t)=(Q:ZMod t)*(a t:ZMod t)-(A:ZMod t) ↔ p≡f0 t [MOD t] := by
    simpa [f0,ht] using (hf t ht).2 p
  have hper (r : ℕ) (hr : r∈B) :
      (1-δ)*(h/(M.totient:ℝ))*W S ≤ ∑ p∈classSurvivors S f0 X h M r,Real.log p := by
    rw [←classSurvivors_weight]
    exact hAP S P M r f0 X h hP hSp hM hSC (hBunit r hr).2 hfu hX hh hhX hlow hhigh hPscale hQscale
  have hsub (r : ℕ) (hr : r∈B) : classSurvivors S f0 X h M r⊆actualChoices Q Y P A c a X h := by
    intro p hp
    have hp' := mem_filter.mp hp
    have hpp := mem_filter.mp hp'.1
    have hpop : p∈primePopulation X h := mem_filter.mpr ⟨hpp.1,hpp.2.1,hpp.2.2.1⟩
    have hpP : P<p := by exact_mod_cast lt_of_le_of_lt hXP hpp.2.1
    obtain ⟨n,hn,hnQ⟩ := allowed_class_admissible hQ hbase hr hpp.2.2.2
      (hband p hpop).1 (hband p hpop).2
    refine mem_filter.mpr ⟨hpop,n,hn,?_⟩
    intro t ht htP
    let _ : Fact t.Prime := ⟨ht⟩
    rcases hcover t ht htP with htQ|htE|htF
    · exact hnQ t htQ
    · have hEt := hE t htE
      have havoid := avoidance_iff (t:=t) (a:=a t) hn.2.2 ((ZMod.isUnit_iff_coprime Q t).mpr hEt.2.2.1)
      intro he
      have he' := havoid.mp he
      by_cases htd : t∣d
      · rw [hEzero t htE htd,mul_zero] at he'
        exact hEt.2.2.2 he'.symm
      · have htS : t∈S := mem_filter.mpr ⟨htE,htd⟩
        exact hp'.2 t htS ((hfe t htS p).mp he')
    · have hFt := hF t htF
      have havoid := avoidance_iff (t:=t) (a:=a t) hn.2.2 ((ZMod.isUnit_iff_coprime Q t).mpr hFt.2.2.1)
      intro he
      have he' := (havoid.mp he).trans hFt.2.2.2.2
      exact ((primeCast_unit hpp.2.2.1 ht (htP.trans hpP)).mul hFt.2.2.2.1).ne_zero he'
  have hdj : (B : Set ℕ).PairwiseDisjoint (classSurvivors S f0 X h M) := by
    intro r hr r' hr' hneq
    exact classSurvivors_disjoint (hBunit r hr).1 (hBunit r' hr').1 hneq
  have hsum := sum_le_sum hper
  have hBsum : (B.card:ℝ)*((1-δ)*(h/(M.totient:ℝ))*W S)≤
      ∑ p∈B.biUnion (classSurvivors S f0 X h M),Real.log p := by
    rw [sum_biUnion hdj]
    simpa only [sum_const,nsmul_eq_mul] using hsum
  have hsumsub : B.biUnion (classSurvivors S f0 X h M)⊆actualChoices Q Y P A c a X h := by
    intro p hp
    obtain ⟨r,hr,hp'⟩ := mem_biUnion.mp hp
    exact hsub r hr hp'
  have hfinal : (B.card:ℝ)*((1-δ)*(h/(M.totient:ℝ))*W S)≤actualWeight Q Y P A c a X h := by
    exact hBsum.trans (sum_le_sum_of_subset_of_nonneg hsumsub (fun p hp _ ↦
      Real.log_nonneg (by exact_mod_cast ((mem_filter.mp (mem_filter.mp hp).1).2.2).one_lt.le)))
  have he : (B.card:ℝ)*((1-δ)*(h/(M.totient:ℝ))*W S) = (1-δ)*(h/(Q:ℝ))*paperWeight E d := by
    rw [←hW]
    calc
      _ = (1-δ)*h*((B.card:ℝ)/(M.totient:ℝ))*W S := by ring
      _ = _ := by rw [hBratio]; ring
  rwa [he] at hfinal

#print axioms actualWeight_nonneg
#print axioms classSurvivors_weight
#print axioms classSurvivors_disjoint
#print axioms uniform_actualM_weight
end
end DotJac20261227.StopActualMPrime177
