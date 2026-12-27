import DotJac20261227.Eq1946EffectiveSource

/-! All inner residue classes of the genuine structured source, not only
those observed by a selected scheme. The source actual count on the
progression is exactly the zero-based j sieve of Lemma231, while every
selected coordinate in Lemma232 is precisely the corresponding class. -/
namespace DotJac20261227.Eq1946ActualSchemeResidueMap
open Finset
open OAI.Erdos970
open ErdosVarianceEffective ErdosInverseAlignment ErdosPrimitiveIntercept ErdosInverseCells
open ErdosVarianceSmallModel
open DotJac20261227.Eq1946EffectiveSource DotJac20261227.Eq1946SmallLiteralSource
open DotJac20261227.Eq1946ActualRelative DotJac20261227.Eq1946RelativeMoments
open scoped BigOperators Classical
noncomputable section

def effectiveResidues (a : ℕ → ℕ) (r : ℚ) (qf : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P,p.Prime) (p : goodPrimes P (H a r qf)) (t : ℕ) : ℕ :=
  (literalLabel p.val qf (primeK P (H a r qf) (C0 a r qf) hP p) (bq a qf:ℤ) (fun t=>(a t:ℤ)) t).val

/-- Each genuine inner prime is coprime to p*qf because all outer factors
strictly exceed U; this does not require it to occur in a sampled layer. -/
theorem actual_inner_coprime (P : Finset ℕ) (U : ℝ) (a : ℕ → ℕ) (r : ℚ) (qf : ℕ)
    (hq : Squarefree qf) (hP : ∀p∈P,p.Prime∧U<(p:ℝ)) (p : goodPrimes P (H a r qf))
    (hOuter : ∀q∈qf.primeFactors,U<(q:ℝ)) (t : ℕ) (ht : t.Prime) (hInner : (t:ℝ)≤U) :
    (p.val*qf).Coprime t := by
  obtain ⟨hprime,hup⟩:=hP p.val (mem_filter.mp p.property).1
  have hlt : t<p.val := by exact_mod_cast hInner.trans_lt hup
  have hpc := (Nat.coprime_primes hprime ht).mpr hlt.ne.symm
  have hqc := full_cofactor_coprime_small qf hq U hOuter t ht hInner
  exact hpc.mul_left hqc

/-- The source literal residue map on every actual inner prime is exactly
the original effective integer congruence, in ordinary Nat/Int.ModEq. -/
theorem effective_residue_hit (a : ℕ → ℕ) (r : ℚ) (qf : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P,p.Prime) (p : goodPrimes P (H a r qf)) (t j : ℕ)
    (ht : t.Prime) (hcop : (p.val*qf).Coprime t) :
    let _ : NeZero p.val := ⟨(hP p.val (mem_filter.mp p.property).1).ne_zero⟩
    Nat.ModEq t j (effectiveResidues a r qf P hP p t) ↔
      Int.ModEq (t:ℤ) (effectiveInteger a r qf p.val (mem_filter.mp p.property).2 (j:ℤ)) (a t:ℤ) := by
  dsimp only
  let _ : NeZero p.val := ⟨(hP p.val (mem_filter.mp p.property).1).ne_zero⟩
  let _ : NeZero t := ⟨ht.ne_zero⟩
  calc
    _ ↔ (j:ZMod t)=(effectiveResidues a r qf P hP p t:ZMod t) := (ZMod.natCast_eq_natCast_iff _ _ _).symm
    _ ↔ (effectiveInteger a r qf p.val (mem_filter.mp p.property).2 (j:ℤ):ZMod t)=(a t:ZMod t) := by
      unfold effectiveResidues
      rw [ZMod.natCast_zmod_val]
      simpa only [Int.cast_natCast] using effective_literal_label a r qf P hP p t hcop (j:ℤ)
    _ ↔ _ := by
      simpa only [Int.cast_natCast] using (ZMod.intCast_eq_intCast_iff (effectiveInteger a r qf p.val (mem_filter.mp p.property).2 (j:ℤ)) (a t:ℤ) t)

/-- True actual zero-based sieve count, including all unselected inner
primes, not merely the tested modulus M0. -/
theorem effective_sieve_count (a : ℕ → ℕ) (r : ℚ) (qf : ℕ) (P T : Finset ℕ) (U : ℝ)
    (hq : Squarefree qf) (hP : ∀p∈P,p.Prime∧U<(p:ℝ)) (p : goodPrimes P (H a r qf))
    (hOuter : ∀q∈qf.primeFactors,U<(q:ℝ)) (hT : ∀t∈T,t.Prime∧(t:ℝ)≤U) (J : ℕ) :
    let _ : NeZero p.val := ⟨(hP p.val (mem_filter.mp p.property).1).1.ne_zero⟩
    ((range J).filter (fun j : ℕ=>∀t∈T,¬Nat.ModEq t j (effectiveResidues a r qf P (fun p hp=>(hP p hp).1) p t)))=
    ((range J).filter (fun j : ℕ=>∀t∈T,¬Int.ModEq (t:ℤ) (effectiveInteger a r qf p.val (mem_filter.mp p.property).2 (j:ℤ)) (a t:ℤ))) := by
  dsimp only
  let _ : NeZero p.val := ⟨(hP p.val (mem_filter.mp p.property).1).1.ne_zero⟩
  classical
  ext j
  simp only [mem_filter]
  constructor
  · rintro ⟨hj,h⟩
    refine ⟨hj,fun t ht hh=>h t ht ?_⟩
    exact (effective_residue_hit a r qf P (fun p hp=>(hP p hp).1) p t j (hT t ht).1
      (actual_inner_coprime P U a r qf hq hP p hOuter t (hT t ht).1 (hT t ht).2)).mpr hh
  · rintro ⟨hj,h⟩
    refine ⟨hj,fun t ht hh=>h t ht ?_⟩
    exact (effective_residue_hit a r qf P (fun p hp=>(hP p hp).1) p t j (hT t ht).1
      (actual_inner_coprime P U a r qf hq hP p hOuter t (hT t ht).1 (hT t ht).2)).mp hh

/-- Observed small and selected coordinates of Lemma232 are exactly the
full source residue map used by the actual sieve and Lemma231. -/
theorem decoder_coordinate_eq {I : Type*} (A : Finset ℕ) (hA : ∀t∈A,t.Prime)
    (q : I → ℕ) (hq : ∀i,(q i).Prime) (a : ℕ → ℕ) (r : ℚ) (qf : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P,p.Prime) (p : goodPrimes P (H a r qf)) :
    let ω:=literalDecoder A hA q hq p.val qf (primeK P (H a r qf) (C0 a r qf) hP p) (bq a qf:ℤ) (fun t=>(a t:ℤ))
    (∀ t : {t//t∈A},(ω.1 t).val=effectiveResidues a r qf P hP p t.val) ∧
    (∀i,(ω.2 i).val=effectiveResidues a r qf P hP p (q i)) := by
  exact ⟨fun _=>rfl,fun _=>rfl⟩

end
end DotJac20261227.Eq1946ActualSchemeResidueMap