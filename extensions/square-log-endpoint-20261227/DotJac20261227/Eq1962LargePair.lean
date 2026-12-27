import OAI.NumberTheory.Jacobsthal.Estimates.SourceLargePairBound

/- Exact pinned-source composition. This draft has not yet been compiled.
   No assumed Weil, smoothing or Schaal interface. -/
open scoped BigOperators
open Filter Finset
open OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970
open OAI.Erdos970.ErdosHyperbolaError
open OAI.Erdos970.ErdosVarianceLargeCount
open OAI.Erdos970.ErdosVarianceLargeScale
open OAI.Erdos970.ErdosPrimeInputs.PrimeProductOmissions

namespace DotJac20261227.Eq1962LargePair

noncomputable def cutoff (R : ℝ) : ℝ := R ^ ((1 : ℝ) / 4800240)

theorem cutoff_level (R : ℝ) (hR : 0 ≤ R) :
    cutoff R ^ (480024 : ℝ) = R ^ ((1 : ℝ) / 10) := by
  unfold cutoff
  rw [← Real.rpow_mul hR]
  norm_num

theorem cutoff_log (R : ℝ) (hR : 0 < R) :
    Real.log (cutoff R) = Real.log R / 4800240 := by
  unfold cutoff
  rw [Real.log_rpow hR]
  ring

theorem main_three : ∃ C v0 : ℝ, 0 < C ∧ 2 ≤ v0 ∧
    ∀ v : ℝ, v0 ≤ v → ∀ H T0 T1 : ℕ,
      0 < H → 0 < T0 → 0 < T1 → T0 ∣ H → H.Coprime T1 →
      ∀ U V s : ℝ, 0 ≤ U → 0 ≤ V → V ≤ 3 * (H : ℝ) → 0 ≤ s →
      sourceMain H T0 T1 U V *
      (∏ t ∈ reducedPrimes ⌊v⌋₊ (H*T1), (1-1/(t : ℝ))) *
      (1+Real.exp (-s/96)) ≤ C*U/((patternCard T0 T1 : ℝ)*Real.log v) := by
  obtain ⟨C, v0, hC, hv0, h⟩ := source_main_uniform_upper
  refine ⟨(3/2)*C, v0, by positivity, hv0, ?_⟩
  intro v hv H T0 T1 hH hT0 hT1 hdiv hcop U V s hU hV hVH hs
  have h' := h v hv H T0 T1 hH hT0 hT1 hdiv hcop U
    (2*V/3) s hU (by positivity) (by linarith) hs
  have heq : sourceMain H T0 T1 U V =
      (3/2) * sourceMain H T0 T1 U (2*V/3) := by
    unfold sourceMain
    ring
  rw [heq]
  calc
    _ = (3/2) * (sourceMain H T0 T1 U (2*V/3) *
         (∏ t ∈ reducedPrimes ⌊v⌋₊ (H*T1), (1-1/(t : ℝ))) *
         (1+Real.exp (-s/96))) := by ring
    _ ≤ (3/2) * (C*U/((patternCard T0 T1 : ℝ)*Real.log v)) :=
       mul_le_mul_of_nonneg_left h' (by norm_num)
    _ = _ := by ring

theorem error_three (R N F U V : ℝ) (hR : 1 < R) (hN : 0 < N)
    (hFlow : 0 ≤ F) (hF : F ≤ R^((1:ℝ)/100))
    (hNlo : R^((4:ℝ)/5) ≤ N) (hNhi : N ≤ R^((101:ℝ)/100))
    (hU : 0 ≤ U) (hUR : U ≤ R) (hV : 0 ≤ V) (hVN : V ≤ 3*N)
    (hlog : 1+Real.log (R^((1:ℝ)/10))≤2*R^((1:ℝ)/20))
    (hconstant : 8≤R^((1:ℝ)/40)) :
    F*N^((3:ℝ)/4)*(2*R^((1:ℝ)/10)*(1+V/N)+(U/N)*(1+Real.log (R^((1:ℝ)/10))))
      ≤ (3/2)*R^((9:ℝ)/10) := by
  have h' := large_error_algebra R N F U (2*V/3) hR hN
    hFlow hF hNlo hNhi hU hUR (by positivity) (by linarith) hlog hconstant
  have hr : 0 ≤ R^((1:ℝ)/10) := Real.rpow_nonneg (by linarith) _
  have hlog0 : 0 ≤ Real.log (R^((1:ℝ)/10)) := by
    apply Real.log_nonneg
    exact Real.one_le_rpow (by linarith) (by norm_num)
  have hW : 0 ≤ (U/N)*(1+Real.log (R^((1:ℝ)/10))) := by positivity
  have hinside :
      2*R^((1:ℝ)/10)*(1+V/N)+(U/N)*(1+Real.log (R^((1:ℝ)/10))) ≤
      (3/2)*(2*R^((1:ℝ)/10)*(1+(2*V/3)/N)+(U/N)*(1+Real.log (R^((1:ℝ)/10)))) := by
    have he : (3/2)*(2*R^((1:ℝ)/10)*(1+(2*V/3)/N)+(U/N)*(1+Real.log (R^((1:ℝ)/10)))) -
        (2*R^((1:ℝ)/10)*(1+V/N)+(U/N)*(1+Real.log (R^((1:ℝ)/10)))) =
        R^((1:ℝ)/10) + (U/N)*(1+Real.log (R^((1:ℝ)/10)))/2 := by ring
    linarith
  calc
    _ ≤ F*N^((3:ℝ)/4)*((3/2)*(2*R^((1:ℝ)/10)*(1+(2*V/3)/N)+(U/N)*(1+Real.log (R^((1:ℝ)/10))))) :=
        mul_le_mul_of_nonneg_left hinside (by positivity)
    _ = (3/2)*(F*N^((3:ℝ)/4)*(2*R^((1:ℝ)/10)*(1+(2*V/3)/N)+(U/N)*(1+Real.log (R^((1:ℝ)/10))))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h' (by norm_num)

noncomputable def primePairs
    (H T0 T1 : ℕ) (C0 k0 p0 p1 m1 : ℤ)
    (x0 x1 y0 y1 : ℝ) (lcI rcI lcJ rcJ : Bool) (v : ℝ) :
    Finset (ℤ × ℤ) :=
  (sourcePairs H T0 T1 C0 k0 p0 p1 m1 1
    x0 x1 y0 y1 lcI rcI lcJ rcJ).filter
      (fun pm => Nat.Prime pm.1.natAbs ∧ v < (pm.1.natAbs : ℝ))

theorem primePairs_subset
    (H T0 T1 : ℕ) (C0 k0 p0 p1 m1 : ℤ)
    (x0 x1 y0 y1 : ℝ) (lcI rcI lcJ rcJ : Bool) (v : ℝ)
    (P : Finset ℕ) (hP : ∀ t ∈ P, t.Prime) (hPv : ∀ t ∈ P, (t : ℝ) ≤ v) :
    primePairs H T0 T1 C0 k0 p0 p1 m1 x0 x1 y0 y1 lcI rcI lcJ rcJ v ⊆
    siftedSourcePairs H T0 T1 C0 k0 p0 p1 m1 x0 x1 y0 y1 lcI rcI lcJ rcJ P := by
  classical
  intro pm hpm
  simp only [primePairs, Finset.mem_filter] at hpm
  simp only [siftedSourcePairs, Finset.mem_filter]
  refine ⟨hpm.1, ?_⟩
  intro t ht hd
  have hd' : t ∣ pm.1.natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
  rcases (Nat.dvd_prime hpm.2.1).mp hd' with ht1 | hte
  · exact (hP t ht).ne_one ht1
  · have h := hPv t ht
    rw [hte] at h
    exact (not_lt_of_ge h) hpm.2.2

/-- Uniform explicit actual prime-pair bound, Eq.1962 rectangle version.
    F-budget is supplied separately by the proven divisor-log subpower theorem. -/
theorem finite_rectangle
    (C v0 : ℝ) (hmain : ∀ v : ℝ, v0 ≤ v → ∀ H T0 T1 : ℕ,
      0 < H → 0 < T0 → 0 < T1 → T0 ∣ H → H.Coprime T1 →
      ∀ U V s : ℝ, 0 ≤ U → 0 ≤ V → V ≤ 3*(H:ℝ) → 0 ≤ s →
      sourceMain H T0 T1 U V *
      (∏ t ∈ reducedPrimes ⌊v⌋₊ (H*T1), (1-1/(t:ℝ))) *
      (1+Real.exp (-s/96)) ≤ C*U/((patternCard T0 T1:ℝ)*Real.log v))
    (hv0 : 2 ≤ v0) (R : ℝ) (hR : 1 < R) (hv : v0 ≤ cutoff R)
    (H T0 T1 : ℕ) (hH : 2 ≤ H) (hT0 : 0 < T0) (hT1 : 0 < T1)
    (hSF : Squarefree T0) (hsupport : ∀ t : ℕ, t.Prime → t ∣ T0 → t ∣ H)
    (hT0H : T0 ∣ H) (hT1N : T1.Coprime (H*T0))
    (C0 k0 p0 p1 m1 : ℤ) (hC0 : Int.gcd C0 (H : ℤ) = 1)
    (hp0 : Int.gcd p0 (T0 : ℤ) = 1) (hp1 : Int.gcd p1 (T1 : ℤ) = 1)
    (x0 x1 y0 y1 : ℝ) (hx : x0 ≤ x1) (hy : y0 ≤ y1)
    (hU : x1-x0 ≤ R) (hV : y1-y0 ≤ 3*(H:ℝ))
    (hNlo : R^((4:ℝ)/5) ≤ ((H*T0:ℕ):ℝ))
    (hNhi : ((H*T0:ℕ):ℝ) ≤ R^((101:ℝ)/100))
    (hFlow : 0 ≤ slowHyperbolaFactor (H*T0) T0)
    (hF : slowHyperbolaFactor (H*T0) T0 ≤ R^((1:ℝ)/100))
    (hlog : 1+Real.log (R^((1:ℝ)/10))≤2*R^((1:ℝ)/20))
    (hc : 8≤R^((1:ℝ)/40)) (lcI rcI lcJ rcJ : Bool) :
    ((primePairs H T0 T1 C0 k0 p0 p1 m1 x0 x1 y0 y1 lcI rcI lcJ rcJ
      (cutoff R)).card : ℝ) ≤
      C*(x1-x0)/((patternCard T0 T1:ℝ)*Real.log (cutoff R)) +
      (3/2)*R^((9:ℝ)/10) := by
  classical
  let v := cutoff R
  let P := reducedPrimes ⌊v⌋₊ (H*T1)
  have hv2 : 2 ≤ v := le_trans hv0 hv
  have hq : 0 < H*T1 := Nat.mul_pos (by omega) hT1
  have hP (t : ℕ) (ht : t ∈ P) : t.Prime :=
    (LargePrimeDeletion.mem_cutoffPrimes.mp (Finset.mem_sdiff.mp ht).1).1
  have hPv (t : ℕ) (ht : t ∈ P) : (t:ℝ) ≤ v :=
    (Nat.le_floor_iff (by linarith [hv2])).mp
      (LargePrimeDeletion.mem_cutoffPrimes.mp (Finset.mem_sdiff.mp ht).1).2
  have hPcop (t : ℕ) (ht : t ∈ P) : t.Coprime (H*T1) := by
    apply (hP t ht).coprime_iff_not_dvd.mpr
    intro hdiv
    exact (Finset.mem_sdiff.mp ht).2 (Nat.mem_primeFactors.mpr ⟨hP t ht,hdiv,hq.ne'⟩)
  have hcop : H.Coprime T1 := hT1N.symm.of_dvd_left (dvd_mul_right H T0)
  have hsieve := source_pair_sieve_upper H T0 T1 hH hT0 hT1 hSF hsupport hT1N
    C0 k0 p0 p1 m1 hC0 hp0 hp1 P hP hPcop v 480024 hv2 (by norm_num)
    hPv x0 x1 y0 y1 hx hy lcI rcI lcJ rcJ
  have hmain' := hmain v hv H T0 T1 (by omega) hT0 hT1 hT0H hcop
    (x1-x0) (y1-y0) 480024 (sub_nonneg.mpr hx) (sub_nonneg.mpr hy) hV (by norm_num)
  have hlev : v ^ (480024 : ℝ) = R ^ ((1:ℝ)/10) := cutoff_level R (by linarith)
  have hlev1 : 1 ≤ v ^ (480024 : ℝ) := by
    rw [hlev]
    exact Real.one_le_rpow (by linarith) (by norm_num)
  have hlevel := hyperbola_level_sum_bound H T0 P v 480024 (x1-x0) (y1-y0)
    hlev1 (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  rw [hlev, hyperbolaEnvelope_factor] at hlevel
  have hN : 0 < ((H*T0 : ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (by omega : 0 < H) hT0
  have hHN : (H:ℝ) ≤ ((H*T0:ℕ):ℝ) := by
    exact_mod_cast (show H ≤ H*T0 by nlinarith)
  have herr := error_three R ((H*T0:ℕ):ℝ) (slowHyperbolaFactor (H*T0) T0)
    (x1-x0) (y1-y0) hR hN hFlow hF hNlo hNhi (sub_nonneg.mpr hx) hU
    (sub_nonneg.mpr hy) (by linarith) hlog hc
  have hcard : ((primePairs H T0 T1 C0 k0 p0 p1 m1 x0 x1 y0 y1 lcI rcI lcJ rcJ v).card:ℝ) ≤
      ((siftedSourcePairs H T0 T1 C0 k0 p0 p1 m1 x0 x1 y0 y1 lcI rcI lcJ rcJ P).card:ℝ) := by
    exact_mod_cast Finset.card_le_card (primePairs_subset H T0 T1 C0 k0 p0 p1 m1
      x0 x1 y0 y1 lcI rcI lcJ rcJ v P hP hPv)
  change ((primePairs H T0 T1 C0 k0 p0 p1 m1 x0 x1 y0 y1 lcI rcI lcJ rcJ v).card : ℝ) ≤ _
  rw [hyperbolaEnvelope_factor] at hsieve
  simp only [P, v] at hcard hsieve hmain' hlevel ⊢
  exact hcard.trans (hsieve.trans (add_le_add hmain' (hlevel.trans herr)))

#print axioms cutoff_level
#print axioms cutoff_log
#print axioms main_three
#print axioms error_three
#print axioms primePairs_subset
#print axioms finite_rectangle
end DotJac20261227.Eq1962LargePair




