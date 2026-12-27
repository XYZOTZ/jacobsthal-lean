import DotJac20261227.StopActualMPrime177

open Finset Filter
open scoped BigOperators Topology Classical
namespace DotJac20261227.StopJointLower177
open StopActualMPrime177 StopWeightedM177 StoppedCongruence177 StopLiftClasses177 PrimeNearFull177
open OAI.Erdos970.EulerWeightedLower
noncomputable section

/-- The hypothetical actual stop count T_p: n in [1,Y], common record hits
at p and all q' factors (equivalently p q' divides Q n−A), and every
prescribed t<P residue avoided. For unit Q at those hit primes and a
squarefree p q', this is exactly the manuscript's T_p. -/
def actualT (Q Y P p q' : ℕ) (A : ℤ) (a : ℕ→ℤ) : Finset ℤ :=
  (Icc (1:ℤ) (Y:ℤ)).filter fun n ↦ ((p:ℤ)*(q':ℤ) ∣ (Q:ℤ)*n-A) ∧
    ∀ t : ℕ,t.Prime → t<P → (n:ZMod t)≠(a t:ZMod t)

def mPool (D : Finset ℕ) (L R e : ℝ) : Finset ℤ := D.biUnion (signedM L R e)

def goodM (Q Y P p q' : ℕ) (A : ℤ) (a : ℕ→ℤ) (X h : ℝ) (M : Finset ℤ) : Finset ℤ :=
  M.filter fun m ↦ p∈actualChoices Q Y P A ((q':ℤ)*m) a X h

/-- For each p, actual m retained by the sieve maps injectively into T_p
using the literal integer equation. No independence or multiplicity loss. -/
theorem goodM_card_le_actualT (Q Y P p q' : ℕ) (A : ℤ) (a : ℕ→ℤ)
    (X h : ℝ) (M : Finset ℤ) (hp : 0<p) (hq : 0<q') :
    (goodM Q Y P p q' A a X h M).card≤(actualT Q Y P p q' A a).card := by
  let S := goodM Q Y P p q' A a X h M
  have hchoose (m : ↥S) : ∃ n : ℤ,admissibleN Q Y A ((q':ℤ)*m.val) p n ∧
      ∀ t : ℕ,t.Prime → t<P → (n:ZMod t)≠(a t:ZMod t) :=
    (mem_filter.mp (mem_filter.mp m.property).2).2
  choose f hf using hchoose
  have hinj : Function.Injective f := by
    intro m m' he
    apply Subtype.ext
    have h1 := (hf m).1.2.2
    have h2 := (hf m').1.2.2
    rw [he] at h1
    exact eq1966_m_unique hp hq (by simpa only [mul_assoc] using h1)
      (by simpa only [mul_assoc] using h2)
  have hsub : S.attach.image f⊆actualT Q Y P p q' A a := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    have hh := hf m
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hh.1.1,hh.1.2.1⟩,⟨m.val,?_⟩,hh.2⟩
    simpa only [mul_assoc] using hh.1.2.2
  calc
    S.card = S.attach.card := card_attach.symm
    _ = (S.attach.image f).card := (card_image_of_injective _ hinj).symm
    _ ≤ _ := card_le_card hsub

lemma signedPool_disjoint (D : Finset ℕ) {P L R e : ℝ} (he : 0<e)
    (hD : ∀ d∈D,0<d ∧ (d:ℝ)<P ∧ P<e/(d:ℝ)) :
    (D : Set ℕ).PairwiseDisjoint (signedM L R e) := by
  intro d hd d' hd' hneq
  exact signedM_disjoint (hD d hd).1 (hD d' hd').1 hneq
    (hD d hd).2.1 (hD d' hd').2.1 he (hD d hd).2.2 (hD d' hd').2.2

/-- Actual signed d,m,p sum is bounded by the actual T_p weighted sum,
with all duplication removed by true unique representation and equation. -/
theorem joint_weight_le_actualT (D : Finset ℕ) {P' L R e : ℝ} (he : 0<e)
    (hD : ∀ d∈D,0<d ∧ (d:ℝ)<P' ∧ P'<e/(d:ℝ))
    (Q Y P q' : ℕ) (hq : 0<q') (A : ℤ) (a : ℕ→ℤ) (X h : ℝ) :
    (∑ d∈D,∑ m∈signedM L R e d,actualWeight Q Y P A ((q':ℤ)*m) a X h)≤
      ∑ p∈primePopulation X h,Real.log p*((actualT Q Y P p q' A a).card:ℝ) := by
  let M := mPool D L R e
  have hdis := signedPool_disjoint D (L:=L) (R:=R) he hD
  have heq : (∑ d∈D,∑ m∈signedM L R e d,actualWeight Q Y P A ((q':ℤ)*m) a X h)=
      ∑ m∈M,actualWeight Q Y P A ((q':ℤ)*m) a X h := by
    exact (sum_biUnion hdis).symm
  rw [heq]
  unfold actualWeight actualChoices
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro p hp
  have hpprime := (mem_filter.mp hp).2.2
  have hlog : 0≤Real.log p := Real.log_nonneg (by exact_mod_cast hpprime.one_lt.le)
  let S := goodM Q Y P p q' A a X h M
  have hs : (∑ m∈M, if (∃ n : ℤ,admissibleN Q Y A ((q':ℤ)*m) p n ∧
        ∀ t : ℕ,t.Prime → t<P → (n:ZMod t)≠(a t:ZMod t)) then Real.log p else 0)=
      (S.card:ℝ)*Real.log p := by
    rw [←sum_filter]
    have heS : M.filter (fun m ↦ ∃ n : ℤ,admissibleN Q Y A ((q':ℤ)*m) p n ∧
          ∀ t : ℕ,t.Prime → t<P → (n:ZMod t)≠(a t:ZMod t))=S := by
      ext m
      simp [S,goodM,actualChoices,hp]
    rw [heS,sum_const,nsmul_eq_mul]
  rw [hs,mul_comm (S.card:ℝ)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast goodM_card_le_actualT Q Y P p q' A a X h M hpprime.pos hq) hlog

lemma actualT_weight_le_count (Q Y P q' : ℕ) (A : ℤ) (a : ℕ→ℤ) {X h : ℝ} (hX : 1≤X) :
    (∑ p∈primePopulation X h,Real.log p*((actualT Q Y P p q' A a).card:ℝ))≤
      Real.log X*(∑ p∈primePopulation X h,((actualT Q Y P p q' A a).card:ℝ)) := by
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have hpp := mem_filter.mp hp
  have hpX : p≤⌊X⌋₊ := by have := mem_range.mp hpp.1; omega
  have hpX' : (p:ℝ)≤X := (Nat.cast_le.mpr hpX).trans (Nat.floor_le (by linarith))
  exact mul_le_mul_of_nonneg_right (Real.log_le_log (by exact_mod_cast hpp.2.2.pos) hpX') (by positivity)

/-- Integrated actual unweighted lower in one real subsegment of §177.3.
Only literal interval/scale/record unit arithmetic remains as hypotheses.
Every counted d,m,p is injected into actual (p,n) of T_p. -/
theorem uniform_actual_joint_lower {α₂ α₃ C α ε δ : ℝ}
    (hα₂ : 0≤α₂) (hα23 : α₂<α₃) (hC : 0<C)
    (hα : 0<α) (hα1 : α<1) (hε : 0<ε) (hδ : 0<δ) (hδ1 : δ≤1) :
    ∃ P₀ : ℝ,2≤P₀ ∧ ∀ᶠ w : ℝ in atTop,
      ∀ (E F : Finset ℕ) (P Q Y q' : ℕ) (A : ℤ) (a : ℕ→ℤ)
        (X h L R e B s : ℝ),
      P₀≤(P:ℝ) → 0<Q → 0<q' → IsUnit (A:ZMod Q) →
      (∀ t∈E,t.Prime ∧ t<P ∧ Q.Coprime t ∧ ((Q:ZMod t)*(a t:ZMod t)-(A:ZMod t))≠0) →
      (∀ t∈F,t.Prime ∧ t<P ∧ Q.Coprime t ∧ (Q:ZMod t)*(a t:ZMod t)-(A:ZMod t)=0) →
      (∀ t : ℕ,t.Prime → t<P → t∈Q.primeFactors ∨ t∈E ∨ t∈F) →
      0<e → 6*e≤R-L → max R (-L)≤B → 0<B → 0<s → B≤(P:ℝ)^s →
      (P:ℝ)^(α+1)<e → (P:ℝ)^(-(1/100):ℝ)≤e/B →
      1<X → 0<h → h≤X → (P:ℝ)≤X-h →
      (∀ m : ℝ, L < m → m < R → ∀ p : ℝ, X-h < p → p ≤ X →
        (Q:ℝ)≤(A:ℝ)+p*(q':ℝ)*m ∧ (A:ℝ)+p*(q':ℝ)*m≤(Q:ℝ)*(Y:ℝ)) →
      (∀ d∈supportedIntegers E ⌊(P:ℝ)^α⌋₊,∀ m∈signedM L R e d,
        IsUnit (((q':ℤ)*m:ℤ):ZMod Q) ∧
        (∀ t∈Q.primeFactors,IsUnit (((q':ℤ)*m:ℤ):ZMod t)) ∧
        (∀ t∈E, t ∣ d → (((q':ℤ)*m:ℤ):ZMod t)=0) ∧
        (∀ t∈E, ¬ t ∣ d → IsUnit (((q':ℤ)*m:ℤ):ZMod t)) ∧
        (∀ t∈F,IsUnit (((q':ℤ)*m:ℤ):ZMod t))) →
      Real.log w*w^α₃≤Real.log X → Real.log X≤2*w →
      Real.log (P:ℝ)≤Real.log w*w^(α₂+(α₃-α₂)/4) →
      Real.log ((Q*radical Q:ℕ):ℝ)+Real.log (X/h)≤C*Real.log w*w^(α₂+(α₃-α₂)/4) →
      ((1-δ)*(h/(Q:ℝ))*(((1-δ)*(R-L-6*e)/(s*Real.log P))*
        (Real.exp (-Real.eulerMascheroniConstant)*(α-ε))))/Real.log X ≤
      ∑ p∈primePopulation X h,((actualT Q Y P p q' A a).card:ℝ) := by
  obtain ⟨P₁,hP₁,hAP⟩ := uniform_actualM_weight hα₂ hα23 hC hδ hδ1
  obtain ⟨P₂,hM⟩ := eventually_atTop.mp (uniform_weighted_signed_lower hα hα1 hε hδ hδ1)
  let P₀ := max P₁ P₂
  refine ⟨P₀,hP₁.trans (le_max_left _ _),?_⟩
  filter_upwards [hAP] with w hAP
  intro E F P Q Y q' A a X h L R e B s hP hQ hq hA hE hF hcover he hI hmax hB hs hBP hlarge hratio hX hh hhX hXP hIcommon hunit hlow hhigh hPscale hQscale
  have hP1 : 1<(P:ℝ) := by linarith [hP₁.trans ((le_max_left P₁ P₂).trans hP)]
  have hP0 : 0<(P:ℝ) := by linarith
  let D := supportedIntegers E ⌊(P:ℝ)^α⌋₊
  have hEsub : E⊆primesThrough (P:ℝ) := by
    intro t ht
    have hh := hE t ht
    unfold primesThrough
    rw [Nat.floor_natCast]
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hh.1.pos,hh.2.1.le⟩,hh.1⟩
  have hD (d : ℕ) (hd : d∈D) : 0<d ∧ (d:ℝ)<P ∧ (P:ℝ)<e/(d:ℝ) := by
    have hdi := mem_Icc.mp (mem_filter.mp hd).1
    have hdpos : 0<d := hdi.1
    have hd0 : 0<(d:ℝ) := by exact_mod_cast hdpos
    have hdP : (d:ℝ)≤(P:ℝ)^α := (Nat.cast_le.mpr hdi.2).trans (Nat.floor_le (Real.rpow_nonneg hP0.le _))
    have hdlt : (d:ℝ)<P := hdP.trans_lt (by
      calc
        (P:ℝ)^α < (P:ℝ)^(1:ℝ) := Real.rpow_lt_rpow_of_exponent_lt hP1 hα1
        _ = _ := Real.rpow_one _)
    have hcut : (P:ℝ)<e/(d:ℝ) := by
      apply (lt_div_iff₀ hd0).mpr
      calc
        (P:ℝ)*(d:ℝ)≤(P:ℝ)*(P:ℝ)^α := mul_le_mul_of_nonneg_left hdP hP0.le
        _ = (P:ℝ)^α*(P:ℝ)^(1:ℝ) := by rw [Real.rpow_one,mul_comm]
        _ = (P:ℝ)^(α+1) := by rw [←Real.rpow_add hP0]
        _ < e := hlarge
    exact ⟨hdpos,hdlt,hcut⟩
  have hMlower := hM (P:ℝ) ((le_max_right P₁ P₂).trans hP) E L R e B s hEsub he hI hmax hB hs hBP hlarge hratio
  let k := (1-δ)*(h/(Q:ℝ))
  have hk : 0≤k := by dsimp [k]; positivity
  have hper (d : ℕ) (hd : d∈D) (m : ℤ) (hm : m∈signedM L R e d) :
      k*paperWeight E d≤actualWeight Q Y P A ((q':ℤ)*m) a X h := by
    have hu := hunit d hd m hm
    have hmI := signedM_sound (hD d hd).1 he (hD d hd).2.2 hm
    have hb (p : ℕ) (hp : p∈primePopulation X h) :
        (Q:ℤ)≤A+(p:ℤ)*((q':ℤ)*m) ∧ A+(p:ℤ)*((q':ℤ)*m)≤(Q:ℤ)*(Y:ℤ) := by
      have hpp := mem_filter.mp hp
      have hpu : p≤⌊X⌋₊ := by have := mem_range.mp hpp.1; omega
      have hpu' := (Nat.cast_le.mpr hpu).trans (Nat.floor_le (by linarith : 0≤X))
      have hb' := hIcommon (m:ℝ) hmI.1 hmI.2.1 (p:ℝ) hpp.2.1 hpu'
      constructor
      · exact_mod_cast (show (Q:ℝ)≤(A:ℝ)+(p:ℝ)*((q':ℝ)*(m:ℝ)) by simpa only [mul_assoc] using hb'.1)
      · exact_mod_cast (show (A:ℝ)+(p:ℝ)*((q':ℝ)*(m:ℝ))≤(Q:ℝ)*(Y:ℝ) by simpa only [mul_assoc] using hb'.2)
    have hF' : ∀ t∈F,t.Prime ∧ t<P ∧ Q.Coprime t ∧ IsUnit (((q':ℤ)*m:ℤ):ZMod t) ∧
        (Q:ZMod t)*(a t:ZMod t)-(A:ZMod t)=0 := by
      intro t ht
      have h := hF t ht
      exact ⟨h.1,h.2.1,h.2.2.1,hu.2.2.2.2 t ht,h.2.2.2⟩
    exact hAP E F P Q Y d A ((q':ℤ)*m) a X h ((le_max_left P₁ P₂).trans hP) hQ hA hu.1 hu.2.1 hE hu.2.2.1 hu.2.2.2.1 hF' hcover hX.le hh hhX hXP hb hlow hhigh hPscale hQscale
  have hsum : k*(∑ d∈D,paperWeight E d*((signedM L R e d).card:ℝ))≤
      ∑ d∈D,∑ m∈signedM L R e d,actualWeight Q Y P A ((q':ℤ)*m) a X h := by
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    have hh := sum_le_sum (fun m hm ↦ hper d hd m hm)
    simpa only [sum_const,nsmul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using hh
  have htotal := (mul_le_mul_of_nonneg_left hMlower hk).trans (hsum.trans
    (joint_weight_le_actualT D he hD Q Y P q' hq A a X h))
  have htotal' := htotal.trans (actualT_weight_le_count Q Y P q' A a hX.le)
  exact (div_le_iff₀ (Real.log_pos hX)).mpr (by simpa only [k,mul_comm] using htotal')

#print axioms goodM_card_le_actualT
#print axioms joint_weight_le_actualT
#print axioms actualT_weight_le_count
#print axioms uniform_actual_joint_lower
end
end DotJac20261227.StopJointLower177
