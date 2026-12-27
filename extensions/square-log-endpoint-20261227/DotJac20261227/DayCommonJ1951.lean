import DotJac20261227.CloudBaseSieve170

open Real Finset JacobsthalQueue.ExactOuterTree JacobsthalQueue.FinalBridge226
open scoped BigOperators
namespace DotJac20261227.DayCommonJ1951
open DotJac20261227.DayOuter1893 DotJac20261227.CloudBaseSieve170
noncomputable section
open Classical

/-- UNTESTED DRAFT. Genuine integer coordinate interval [lo,lo+len).
Each p has exactly its supplied signed residue class; no abstract count. -/
def avoidInterval (lo len : ℕ) (P : Finset ℕ) (a : ℕ→ℤ) : Finset ℤ :=
  (Finset.Ico (lo:ℤ) ((lo:ℤ)+len)).filter fun j=>∀ p∈P,¬(p:ℤ)∣j-a p

/-- Translate an arbitrary coordinate interval into the previously checked
positive-integer count with an empty hit modulus. -/
theorem translate_to_base (lo len : ℕ) (P : Finset ℕ) (a : ℕ→ℤ) :
    ((avoidInterval lo len P a).card:ℝ)=
      base len ∅ P (fun p=>a p-(lo:ℤ)+1) := by
  let e : ℤ ↪ ℤ := ⟨fun x=>x+(lo:ℤ)-1,by intro x y he; change x+(lo:ℤ)-1=y+(lo:ℤ)-1 at he; omega⟩
  have hm : (actualBase len ∅ P (fun p=>a p-(lo:ℤ)+1)).map e =
      avoidInterval lo len P a := by
    ext j
    constructor
    · intro hj
      obtain ⟨x,hx,rfl⟩:=mem_map.mp hj
      have hh : x∈Finset.Icc (1:ℤ) len ∧
          (∀ p∈(∅:Finset ℕ),(p:ℤ)∣x-(a p-(lo:ℤ)+1)) ∧
          ∀ p∈P,¬(p:ℤ)∣x-(a p-(lo:ℤ)+1) := mem_filter.mp hx
      obtain ⟨hx1,hx2⟩:=mem_Icc.mp hh.1
      apply mem_filter.mpr
      refine ⟨mem_Ico.mpr ⟨?_,?_⟩,?_⟩
      · change (lo:ℤ)≤x+(lo:ℤ)-1; omega
      · change x+(lo:ℤ)-1<(lo:ℤ)+len; omega
      · intro p hp
        change ¬(p:ℤ)∣x+(lo:ℤ)-1-a p
        rw [show x+(lo:ℤ)-1-a p=x-(a p-(lo:ℤ)+1) by ring]
        exact hh.2.2 p hp
    · intro hj
      obtain ⟨hj0,havoid⟩:=mem_filter.mp hj
      obtain ⟨hjl,hju⟩:=mem_Ico.mp hj0
      let x : ℤ := j-(lo:ℤ)+1
      apply mem_map.mpr
      refine ⟨x,?_,?_⟩
      · apply mem_filter.mpr
        refine ⟨mem_Icc.mpr ⟨?_,?_⟩,?_,?_⟩
        · dsimp [x]; omega
        · dsimp [x]; omega
        · simp
        · intro p hp
          rw [show x-(a p-(lo:ℤ)+1)=j-a p by dsimp [x]; ring]
          exact havoid p hp
      · change x+(lo:ℤ)-1=j
        dsimp [x]
        ring
  unfold base
  rw [←hm,card_map]

/-- Existing actual uniform small sieve is sufficient for any padded
coordinate interval. In particular no new BT/fundamental sieve premise. -/
theorem actual_small_interval_upper :
    ∃ C u₀:ℝ,0<C ∧ 2≤u₀ ∧ ∀ u:ℝ,u₀≤u→∀ lo len : ℕ,∀ a:ℕ→ℤ,
      0<len → (9/10:ℝ)≤log (len:ℝ)/log u →
      ((avoidInterval lo len (Nat.primesLE ⌊u⌋₊) a).card:ℝ)≤C*len*V u := by
  obtain ⟨C,u₀,hC,hu₀,hup⟩:=upper_actual_base
  refine ⟨C,u₀,hC,hu₀,?_⟩
  intro u hu lo len a hlen hratio
  rw [translate_to_base]
  have ht := hup u hu len ∅ (fun p=>a p-(lo:ℤ)+1)
  simp only [prod_empty,Nat.cast_one,div_one] at ht
  exact ht hlen (by simp) hratio

theorem avoid_mono_length {lo L J:ℕ} (hLJ:L≤J) (P:Finset ℕ) (a:ℕ→ℤ) :
    avoidInterval lo L P a⊆avoidInterval lo J P a := by
  intro j hj
  obtain ⟨hI,hA⟩:=mem_filter.mp hj
  obtain ⟨hlo,hhi⟩:=mem_Ico.mp hI
  apply mem_filter.mpr
  have hLJz : (L:ℤ)≤J := by exact_mod_cast hLJ
  exact ⟨mem_Ico.mpr ⟨hlo,by omega⟩,hA⟩

/-- Exact inclusion of the full-common survivor difference in a
small-prime-only padding interval, including a zero actual excess. -/
theorem excess_subset {L J pad:ℕ} (hpad:J≤L+pad)
    (small P : Finset ℕ) (hsmall:small⊆P) (a:ℕ→ℤ) :
    avoidInterval 0 J P a \ avoidInterval 0 L P a⊆avoidInterval L pad small a := by
  intro j hj
  obtain ⟨hjJ,hjL⟩:=mem_sdiff.mp hj
  obtain ⟨hIJ,havoid⟩:=mem_filter.mp hjJ
  obtain ⟨hj0,hjhi⟩:=mem_Ico.mp hIJ
  have hL : (L:ℤ)≤j := by
    by_contra! hh
    apply hjL
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hj0,by simpa using hh⟩,havoid⟩
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hL,?_⟩,fun p hp=>havoid p (hsmall hp)⟩
  have hpadz : (J:ℤ)≤(L:ℤ)+pad := by exact_mod_cast hpad
  simp only [Nat.cast_zero,zero_add] at hjhi
  omega

theorem excess_card {L J pad:ℕ} (hLJ:L≤J) (hpad:J≤L+pad)
    (small P : Finset ℕ) (hsmall:small⊆P) (a:ℕ→ℤ) :
    0≤((avoidInterval 0 J P a).card:ℝ)-(avoidInterval 0 L P a).card ∧
      ((avoidInterval 0 J P a).card:ℝ)-(avoidInterval 0 L P a).card≤
        (avoidInterval L pad small a).card := by
  have hsub:=avoid_mono_length (lo:=0) hLJ P a
  have hn:=card_le_card hsub
  have hsd:=card_sdiff_of_subset hsub
  have hpd:=card_le_card (excess_subset hpad small P hsmall a)
  have hcast : (((avoidInterval 0 J P a).card-(avoidInterval 0 L P a).card:ℕ):ℝ)=
      ((avoidInterval 0 J P a).card:ℝ)-(avoidInterval 0 L P a).card :=
    Nat.cast_sub hn
  have hreal : (((avoidInterval 0 J P a \ avoidInterval 0 L P a).card:ℕ):ℝ)≤
      (avoidInterval L pad small a).card := by exact_mod_cast hpd
  rw [hsd,hcast] at hreal
  exact ⟨sub_nonneg.mpr (by exact_mod_cast hn),hreal⟩

/-- Exact comparison of different normalizers: the signs of the two
contributions oppose, so the loss is C*η, not 2*C*η. -/
theorem normalizer_error {J Jstar V₀ N Nstar C η:ℝ}
    (hJ:0<J) (hstar:0<Jstar) (hV:0<V₀) (hC:0≤C)
    (hN:0≤Nstar) (hNu:Nstar≤C*Jstar*V₀)
    (hgap:0≤J-Jstar) (hgapU:J-Jstar≤η*J)
    (hcount:0≤N-Nstar) (hcountU:N-Nstar≤C*η*J*V₀) :
    |N/(J*V₀)-Nstar/(Jstar*V₀)|≤C*η := by
  let x:ℝ:=(N-Nstar)/(J*V₀)
  let y:ℝ:=(Nstar/(Jstar*V₀))*((J-Jstar)/J)
  have hx0 : 0≤x := div_nonneg hcount (mul_nonneg hJ.le hV.le)
  have hx : x≤C*η := by
    apply (div_le_iff₀ (mul_pos hJ hV)).mpr
    simpa only [mul_assoc] using hcountU
  have hy0 : 0≤y := by
    exact mul_nonneg (div_nonneg hN (mul_nonneg hstar.le hV.le))
      (div_nonneg hgap hJ.le)
  have hy : y≤C*η := by
    apply mul_le_mul
    · apply (div_le_iff₀ (mul_pos hstar hV)).mpr
      simpa only [mul_assoc] using hNu
    · exact (div_le_iff₀ hJ).mpr hgapU
    · exact div_nonneg hgap hJ.le
    · exact hC
  have he : N/(J*V₀)-Nstar/(Jstar*V₀)=x-y := by
    dsimp only [x,y]
    field_simp [hJ.ne',hstar.ne',hV.ne']; ring
  rw [he]
  exact abs_le.mpr ⟨by linarith only [hx0,hy],by linarith only [hx,hy0]⟩

/-- Actual finite source counts at L and extension J with exact relative
normalizer Jstar=Y/(pq). Hypotheses are only CRT interval geometry and
padding length/relative size (to be discharged with Eq1950SharedCRT and
log_w Jstar≥Rlev−g−o(1)); all sieve counts are built and bounded here. -/
theorem actual_normalized_padding :
    ∃ C u₀:ℝ,0<C ∧ 2≤u₀ ∧ ∀ u:ℝ,u₀≤u→∀ (P:Finset ℕ) (a:ℕ→ℤ)
      (L J pad:ℕ) (Jstar η:ℝ),
      (Nat.primesLE ⌊u⌋₊)⊆P → 0<L → 0<pad → L≤J → J≤L+pad →
      0<Jstar → Jstar≤(J:ℝ) → (L:ℝ)≤2*Jstar →
      0≤η → (J:ℝ)-Jstar≤η*J → (pad:ℝ)≤η*J →
      (9/10:ℝ)≤log (L:ℝ)/log u → (9/10:ℝ)≤log (pad:ℝ)/log u →
      |((avoidInterval 0 J P a).card:ℝ)/(J*V u)-
        ((avoidInterval 0 L P a).card:ℝ)/(Jstar*V u)|≤C*η := by
  obtain ⟨C,u₀,hC,hu₀,hup⟩:=actual_small_interval_upper
  refine ⟨2*C,u₀,by positivity,hu₀,?_⟩
  intro u hu P a L J pad Jstar η hsmall hL hpad0 hLJ hpad hstar hstarJ hLstar
    hη hgap hpadU hLlog hpadlog
  let small:=Nat.primesLE ⌊u⌋₊
  have hV:=V_positive u
  have hv0 : 0<(J:ℝ) := by exact_mod_cast hL.trans_le hLJ
  have hsmallL : avoidInterval 0 L P a⊆avoidInterval 0 L small a := by
    intro j hj
    obtain ⟨hI,hA⟩:=mem_filter.mp hj
    exact mem_filter.mpr ⟨hI,fun p hp=>hA p (hsmall hp)⟩
  have hlo : ((avoidInterval 0 L P a).card:ℝ)≤C*L*V u := by
    exact (show ((avoidInterval 0 L P a).card:ℝ)≤
      (avoidInterval 0 L small a).card by exact_mod_cast card_le_card hsmallL).trans
      (hup u hu 0 L a hL hLlog)
  have hlo' : ((avoidInterval 0 L P a).card:ℝ)≤(2*C)*Jstar*V u := by
    apply hlo.trans
    nlinarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLstar hC.le) hV.le]
  obtain ⟨hcount,hcountU⟩:=excess_card hLJ hpad small P hsmall a
  have hpadB := hcountU.trans (hup u hu L pad a hpad0 hpadlog)
  have hpadB' : ((avoidInterval 0 J P a).card:ℝ)-(avoidInterval 0 L P a).card≤
      (2*C)*η*J*V u := by
    apply hpadB.trans
    have hh:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpadU hC.le) hV.le
    nlinarith only [hh,show 0≤C*η*(J:ℝ)*V u by positivity]
  exact normalizer_error hv0 hstar hV (by positivity) (Nat.cast_nonneg _) hlo'
    (sub_nonneg.mpr hstarJ) hgap hcount hpadB'

#print axioms translate_to_base
#print axioms actual_small_interval_upper
#print axioms excess_subset
#print axioms excess_card
#print axioms normalizer_error
#print axioms actual_normalized_padding
end
end DotJac20261227.DayCommonJ1951



