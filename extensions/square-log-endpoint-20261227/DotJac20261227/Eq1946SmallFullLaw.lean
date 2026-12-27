import DotJac20261227.Eq1946SmallMeasure

/-! True small-H measure of §176.4: exact conditional k0 law from a
literal complete integer T0 period, arbitrary p-unit choices, and the
actual translated m rows. The resulting reference product is independent
of all conditional p,m choices because of the affine cardinality theorem. -/
namespace DotJac20261227.Eq1946SmallFullLaw
open Finset
open DotJac20261227.Eq1946SmallRows DotJac20261227.Eq1946SmallJoint
open DotJac20261227.Eq1946SmallAffine DotJac20261227.Eq1946SmallPeriod
open DotJac20261227.Eq1946SmallRealRows DotJac20261227.Eq1946SmallMeasure
open scoped BigOperators Classical
noncomputable section

def kClasses (B S : Finset ℕ) (beta : ∀t:ℕ,ZMod t) (p : ∀t:ℕ,(ZMod t)ˣ)
    (j : ℕ→ℤ) (P : Finset ℤ) (t : ℕ) : Finset ℕ :=
  if t∈B then {affine 0 (beta t) 1 (p t) (j t:ZMod t)}
  else if t∈S then allowed 0 (beta t) 1 (p t) P
  else range t

def kCard (B S : Finset ℕ) (P : Finset ℤ) (t : ℕ) : ℕ :=
  if t∈B then 1 else if t∈S then t-(P.image (fun j:ℤ=>(j:ZMod t))).card else t

theorem kClasses_lt (B S : Finset ℕ) (beta : ∀t:ℕ,ZMod t) (p : ∀t:ℕ,(ZMod t)ˣ)
    (j : ℕ→ℤ) (P : Finset ℤ) (t : ℕ) (ht : t.Prime)
    (x : ℕ) (hx : x∈kClasses B S beta p j P t) : x<t := by
  let _ : NeZero t := ⟨ht.ne_zero⟩
  unfold kClasses at hx
  split_ifs at hx with hB hS
  · rw [mem_singleton] at hx
    rw [hx]
    exact affine_lt _ _ _ _ _
  · exact mem_range.mp (mem_sdiff.mp hx).1
  · exact mem_range.mp hx

theorem kClasses_card (B S : Finset ℕ) (beta : ∀t:ℕ,ZMod t) (p : ∀t:ℕ,(ZMod t)ˣ)
    (j : ℕ→ℤ) (P : Finset ℤ) (t : ℕ) (ht : t.Prime) :
    (kClasses B S beta p j P t).card=kCard B S P t := by
  let _ : NeZero t := ⟨ht.ne_zero⟩
  unfold kClasses kCard
  split_ifs <;> simp [allowed_card]

def actualKEvent (T B S : Finset ℕ) (beta : ∀t:ℕ,ZMod t) (p : ∀t:ℕ,(ZMod t)ˣ)
    (j : ℕ→ℤ) (P : Finset ℤ) : Finset ℕ :=
  (range (∏ t∈T,t)).filter (fun k:ℕ =>
    (∀ t∈B,(k:ZMod t)+(p t:ZMod t)*(j t:ZMod t)=beta t) ∧
    (∀ t∈S,∀ i∈P,(k:ZMod t)+(p t:ZMod t)*(i:ZMod t)≠beta t))

/-- The literal T0 congruence conditions k0+p*j=beta at every selected
prime are the actual CRT period, including all simultaneous small tests. -/
theorem k_event_rows (T B S : Finset ℕ) (hT : ∀ t∈T,t.Prime)
    (hBT : B⊆T) (hST : S⊆T) (hBS : Disjoint B S)
    (beta : ∀t:ℕ,ZMod t) (p : ∀t:ℕ,(ZMod t)ˣ)
    (j : ℕ→ℤ) (P : Finset ℤ) :
    actualKEvent T B S beta p j P =
      rows (∏ t∈T,t) 1 0 T (kClasses B S beta p j P) := by
  ext n
  simp only [actualKEvent,rows,DotJac20261227.Eq1941ActualCRT.prog,mem_filter]
  have ho : n≡0 [MOD 1] := by simp [Nat.ModEq,Nat.mod_one]
  rw [and_iff_left ho]
  constructor
  · rintro ⟨hn,hB,hS⟩
    refine ⟨hn,?_⟩
    intro t ht
    let _ : NeZero t := ⟨(hT t ht).ne_zero⟩
    by_cases h1 : t∈B
    · rw [kClasses,ite_eq_left h1,mem_singleton]
      apply (test_iff 0 (beta t) 1 (p t) n (j t)).mp
      simpa only [Units.val_one,one_mul,zero_add] using hB t h1
    · rw [kClasses,ite_eq_right h1]
      by_cases h2 : t∈S
      · rw [ite_eq_left h2,allowed_mem_iff]
        simpa only [Units.val_one,one_mul,zero_add] using hS t h2
      · rw [ite_eq_right h2]
        exact mem_range.mpr (Nat.mod_lt _ (hT t ht).pos)
  · rintro ⟨hn,hall⟩
    refine ⟨hn,?_,?_⟩
    · intro t ht
      let _ : NeZero t := ⟨(hT t (hBT ht)).ne_zero⟩
      have hh := hall t (hBT ht)
      rw [kClasses,ite_eq_left ht,mem_singleton] at hh
      simpa only [Units.val_one,one_mul,zero_add] using
        (test_iff 0 (beta t) 1 (p t) n (j t)).mpr hh
    · intro t ht i hi
      let _ : NeZero t := ⟨(hT t (hST ht)).ne_zero⟩
      have hnt : t∉B := fun hb=>Finset.disjoint_left.mp hBS hb ht
      have hh := hall t (hST ht)
      rw [kClasses,ite_eq_right hnt,ite_eq_left ht,allowed_mem_iff] at hh
      simpa only [Units.val_one,one_mul,zero_add] using hh i hi

def kReference (T B S : Finset ℕ) (P : Finset ℤ) : ℝ :=
  ∏ t∈T,(kCard B S P t:ℝ)/t

theorem k_event_exact (T B S : Finset ℕ) (hT : ∀ t∈T,t.Prime)
    (hBT : B⊆T) (hST : S⊆T) (hBS : Disjoint B S)
    (beta : ∀t:ℕ,ZMod t) (p : ∀t:ℕ,(ZMod t)ˣ)
    (j : ℕ→ℤ) (P : Finset ℤ) :
    ((actualKEvent T B S beta p j P).card:ℝ)/(∏ t∈T,(t:ℝ)) =
       kReference T B S P := by
  rw [k_event_rows T B S hT hBT hST hBS beta p j P]
  rw [uniform_period T (kClasses B S beta p j P) hT
    (fun t ht a ha=>kClasses_lt B S beta p j P t (hT t ht) a ha)]
  unfold kReference density
  apply prod_congr rfl
  intro t ht
  rw [kClasses_card B S beta p j P t (hT t ht)]

/-- The precisely normalized true m law, whose mass is H/(J*phi(H))
per coprime row. This is a positive measure, not necessarily probability
outside the specified joint events. -/
theorem normalized_m_relative (J H Q : ℕ) (hJ : 0<J) (hH : 0<H) (hQ : 0<Q)
    (count : ℕ) (P ε : ℝ) (_hε : 0≤ε)
    (hcount : |(count:ℝ)-((J:ℝ)*(H.totient:ℝ)/((H:ℝ)*Q))*P| ≤
      ε*(((J:ℝ)*(H.totient:ℝ)/((H:ℝ)*Q))*P)) :
    |((H:ℝ)/((J:ℝ)*H.totient))*(count:ℝ)-P/Q|≤ε*(P/Q) := by
  have hφ : 0<(H.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hH
  have hJ' : 0<(J:ℝ) := by exact_mod_cast hJ
  have hH' : 0<(H:ℝ) := by exact_mod_cast hH
  have hQ' : 0<(Q:ℝ) := by exact_mod_cast hQ
  let W := (H:ℝ)/((J:ℝ)*H.totient)
  let L := (J:ℝ)*(H.totient:ℝ)/((H:ℝ)*Q)
  have hW : 0≤W := by dsimp [W]; positivity
  have hWL : W*L*P=P/Q := by dsimp [W,L]; field_simp
  change |W*(count:ℝ)-P/Q|≤_
  rw [←hWL,show W*(count:ℝ)-W*L*P=W*((count:ℝ)-L*P) by ring,abs_mul,abs_of_nonneg hW]
  calc
    _ ≤ W*(ε*(L*P)) := mul_le_mul_of_nonneg_left hcount hW
    _ = _ := by ring

/-- Actual small-H positive measure, averaging uniform p-unit choices and
the complete integer k0 period. This consumes a verified quantitative
bound on the counted actual m-row (from actual_event_relative), not an
independent-model assumption on m. -/
theorem full_conditional_joint {U : Type*} [DecidableEq U]
    (choices : Finset U) (hchoices : choices.Nonempty)
    (J H Q : ℕ) (hJ : 0<J) (hH : 0<H) (hQ : 0<Q)
    (R : U→Finset ℕ) (P1 ε : ℝ) (hε : 0≤ε)
    (hcount : ∀ a∈choices, |((R a).card:ℝ)-
       ((J:ℝ)*(H.totient:ℝ)/((H:ℝ)*Q))*P1| ≤
       ε*(((J:ℝ)*(H.totient:ℝ)/((H:ℝ)*Q))*P1))
    (T B S : Finset ℕ) (hT : ∀ t∈T,t.Prime)
    (hBT : B⊆T) (hST : S⊆T) (hBS : Disjoint B S)
    (beta : ∀t:ℕ,ZMod t) (p : U→ℕ→∀t:ℕ,(ZMod t)ˣ)
    (j : ℕ→ℤ) (P0 : Finset ℤ) :
    |(∑ a∈choices,∑ n∈R a,((H:ℝ)/((J:ℝ)*H.totient))*
       (((actualKEvent T B S beta (p a n) j P0).card:ℝ)/(∏ t∈T,(t:ℝ))))/
         (choices.card:ℝ) - (P1/Q)*kReference T B S P0| ≤
      ε*((P1/Q)*kReference T B S P0) := by
  let W := (H:ℝ)/((J:ℝ)*H.totient)
  let K := kReference T B S P0
  have hK : 0≤K := by unfold K kReference; positivity
  have hsum (a : U) (ha : a∈choices) :
      (∑ n∈R a,W*(((actualKEvent T B S beta (p a n) j P0).card:ℝ)/(∏ t∈T,(t:ℝ)))) =
       (W*((R a).card:ℝ))*K := by
    simp_rw [k_event_exact T B S hT hBT hST hBS beta _ j P0]
    rw [sum_const,nsmul_eq_mul]
    ring
  let f : U→ℝ := fun a=>(W*((R a).card:ℝ))*K
  have hf (a : U) (ha : a∈choices) : |f a-(P1/Q)*K|≤ε*((P1/Q)*K) := by
    have hh := normalized_m_relative J H Q hJ hH hQ (R a).card P1 ε hε (hcount a ha)
    dsimp [f]
    rw [←sub_mul,abs_mul,abs_of_nonneg hK]
    calc
      _ ≤ (ε*(P1/Q))*K := mul_le_mul_of_nonneg_right hh hK
      _ = _ := by ring
  have he : (∑ a∈choices,∑ n∈R a,W*(((actualKEvent T B S beta (p a n) j P0).card:ℝ)/(∏ t∈T,(t:ℝ))))=
      ∑ a∈choices,f a := sum_congr rfl hsum
  change |(∑ a∈choices,∑ n∈R a,W*(((actualKEvent T B S beta (p a n) j P0).card:ℝ)/(∏ t∈T,(t:ℝ))))/
           (choices.card:ℝ)-(P1/Q)*K|≤_
  rw [he]
  exact uniform_average_relative choices hchoices f ((P1/Q)*K) ε hf


/-- This is exactly the independent uniform model reference product:
one 1/t factor per prescribed big class, and one correct overlapping
forbidden-class retention per small prime. Unselected factors are one. -/
theorem kReference_independent (T B S : Finset ℕ) (hT : ∀t∈T,t.Prime)
    (hBT : B⊆T) (hST : S⊆T) (hBS : Disjoint B S) (P : Finset ℤ) :
    kReference T B S P = (∏ t∈B,(t:ℝ)⁻¹)*(∏ t∈S,(1-actualDensity P t)) := by
  have he (t : ℕ) (ht : t∈T) :
      (kCard B S P t:ℝ)/t =
        (if t∈B then (t:ℝ)⁻¹ else 1)*(if t∈S then 1-actualDensity P t else 1) := by
    have hp := hT t ht
    let _ : NeZero t := ⟨hp.ne_zero⟩
    have hp' : 0<(t:ℝ) := by exact_mod_cast hp.pos
    have hcard : (P.image (fun j:ℤ=>(j:ZMod t))).card≤t := by
      calc
        _ = (forbidden (0:ZMod t) 0 1 1 P).card := (forbidden_card _ _ _ _ _).symm
        _ ≤ (range t).card := card_le_card (forbidden_subset _ _ _ _ _)
        _ = _ := card_range _
    by_cases hb : t∈B
    · have hn : t∉S := fun hs=>Finset.disjoint_left.mp hBS hb hs
      simp [kCard,hb,hn,one_div]
    · by_cases hs : t∈S
      · simp only [kCard,hb,hs,ite_false,ite_true,one_mul,actualDensity,Nat.cast_sub hcard]
        field_simp
      · simp [kCard,hb,hs,hp'.ne']
  unfold kReference
  rw [show (∏ t∈T,(kCard B S P t:ℝ)/t)=
      ∏ t∈T,((if t∈B then (t:ℝ)⁻¹ else 1)*(if t∈S then 1-actualDensity P t else 1))
    from prod_congr rfl he,prod_mul_distrib,←prod_filter,←prod_filter]
  have h1 : T.filter (fun t=>t∈B)=B := by
    ext t
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun ht=>hBT ht)
  have h2 : T.filter (fun t=>t∈S)=S := by
    ext t
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun ht=>hST ht)
  rw [h1,h2]
end
end DotJac20261227.Eq1946SmallFullLaw


