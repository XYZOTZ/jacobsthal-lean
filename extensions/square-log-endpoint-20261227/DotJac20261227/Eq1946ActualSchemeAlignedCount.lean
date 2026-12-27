import DotJac20261227.Eq1946ActualSchemeResidueMap
import OAI.NumberTheory.Jacobsthal.Estimates.EffectiveSurvivors

/-! At a genuinely aligned prime (not an arbitrary hypothetical source),
the actual paper modulus count equals the literal j-sieve with the full
inner residue map, at the true original interval length. Enlarging to
the common J is monotone; its quantitative extension loss is separate. -/
namespace DotJac20261227.Eq1946ActualSchemeAlignedCount
open Finset
open OAI.Erdos970
open ErdosVarianceEffective ErdosInverseAlignment ErdosInverseCounts ErdosInverseHits
open ErdosVarianceSmallModel
open DotJac20261227.Eq1946EffectiveSource DotJac20261227.Eq1946ActualSchemeResidueMap
open scoped BigOperators Classical
noncomputable section

def zeroSieve (J : ℕ) (T : Finset ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  (range J).filter (fun j=>∀t∈T,¬Nat.ModEq t j (a t))

theorem zeroSieve_mono (T : Finset ℕ) (a : ℕ → ℕ) {J K : ℕ} (hJK : J≤K) :
    zeroSieve J T a⊆zeroSieve K T a := by
  intro j hj
  obtain ⟨hJ,hs⟩:=mem_filter.mp hj
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hJ).trans_le hJK),hs⟩

/-- For every p whose actual a_p agrees with r, the original count at
p*qf is exactly the zero-based j-sieve using all actual inner prime
classes, on its true length (not merely unspecified representative). -/
theorem actual_aligned_zero_count (Y : ℕ) (a : ℕ → ℕ) (r : ℚ) (qf : ℕ) (P T : Finset ℕ) (U : ℝ)
    (hq : Squarefree qf) (hP : ∀p∈P,p.Prime∧U<(p:ℝ)) (p : goodPrimes P (H a r qf))
    (hOuter : ∀q∈qf.primeFactors,U<(q:ℝ)) (hT : ∀t∈T,t.Prime∧(t:ℝ)≤U)
    (hqp : qf.Coprime p.val) (hAlign : aligns (fun t=>(a t:ℤ)) r p.val) :
    let _ : NeZero p.val := ⟨(hP p.val (mem_filter.mp p.property).1).1.ne_zero⟩
    let J:=hitLength Y (p.val*qf) (effectiveBase a r qf p.val (mem_filter.mp p.property).2)
    modulusCount Y T a (p.val*qf)=((zeroSieve J T (effectiveResidues a r qf P (fun p hp=>(hP p hp).1) p)).card:ℤ) := by
  dsimp only
  let _ : NeZero p.val := ⟨(hP p.val (mem_filter.mp p.property).1).1.ne_zero⟩
  have hprime := (hP p.val (mem_filter.mp p.property).1).1
  have hps : p.val∉T := by
    intro ht
    exact not_lt_of_ge (hT p.val ht).2 (hP p.val (mem_filter.mp p.property).1).2
  rw [actual_aligned_count_eq_effective_card Y T a r qf hq p.val hprime hqp (mem_filter.mp p.property).2 hps hAlign]
  congr 1
  let J:=hitLength Y (p.val*qf) (effectiveBase a r qf p.val (mem_filter.mp p.property).2)
  have hS := effective_sieve_count a r qf P T U hq hP p hOuter hT J
  change (effectiveSurvivors Y T a r qf p.val (mem_filter.mp p.property).2).card=(zeroSieve J T (effectiveResidues a r qf P (fun p hp=>(hP p hp).1) p)).card
  unfold zeroSieve
  rw [hS]
  congr 1
  ext j
  simp only [effectiveSurvivors,mem_filter,mem_range]
  constructor
  · rintro ⟨hj,hs⟩
    refine ⟨hj,fun t ht he=>hs t ht ?_⟩
    have h := he
    rw [←effectiveInteger_nat_coordinate] at h
    exact Int.natCast_modEq_iff.mp h
  · rintro ⟨hj,hs⟩
    refine ⟨hj,fun t ht he=>hs t ht ?_⟩
    have h:=Int.natCast_modEq_iff.mpr (show Nat.ModEq t _ _ from he)
    rwa [effectiveInteger_nat_coordinate] at h

/-- Safe common-interval extension: actual aligned count is at most
the literal common-J count whenever the common length covers it. -/
theorem actual_aligned_common_upper (Y J : ℕ) (a : ℕ → ℕ) (r : ℚ) (qf : ℕ) (P T : Finset ℕ) (U : ℝ)
    (hq : Squarefree qf) (hP : ∀p∈P,p.Prime∧U<(p:ℝ)) (p : goodPrimes P (H a r qf))
    (hOuter : ∀q∈qf.primeFactors,U<(q:ℝ)) (hT : ∀t∈T,t.Prime∧(t:ℝ)≤U)
    (hqp : qf.Coprime p.val) (hAlign : aligns (fun t=>(a t:ℤ)) r p.val) :
    let _ : NeZero p.val := ⟨(hP p.val (mem_filter.mp p.property).1).1.ne_zero⟩
    hitLength Y (p.val*qf) (effectiveBase a r qf p.val (mem_filter.mp p.property).2)≤J  → 
    modulusCount Y T a (p.val*qf)≤((zeroSieve J T (effectiveResidues a r qf P (fun p hp=>(hP p hp).1) p)).card:ℤ) := by
  dsimp only
  intro hJ
  rw [actual_aligned_zero_count Y a r qf P T U hq hP p hOuter hT hqp hAlign]
  exact_mod_cast card_le_card (zeroSieve_mono T _ hJ)

end
end DotJac20261227.Eq1946ActualSchemeAlignedCount