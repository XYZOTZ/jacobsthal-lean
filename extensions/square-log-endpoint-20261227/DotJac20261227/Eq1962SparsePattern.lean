import DotJac20261227.Eq1962UniformRectangle
import OAI.NumberTheory.Jacobsthal.Primes.FullPrimeEventFibres

open Filter Finset
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.ErdosVarianceLargeMap OAI.Erdos970.ErdosVarianceSmallModel
open OAI.Erdos970.ErdosLargeHeightBlocks OAI.Erdos970.ErdosInversePrimeBin
open OAI.Erdos970.ErdosHyperbolaError OAI.Erdos970.ErdosVarianceLargeCount
open DotJac20261227.Eq1962LargePair

namespace DotJac20261227.Eq1962SparsePattern

/-- Literal (1961) residue tuple, not the (different) full prime cutoff model. -/
abbrev Pattern := ℤ × ℤ × ℤ × ℤ

noncomputable def shape (R theta : ℝ) (H T0 T1 : ℕ) (C0 : ℤ)
    (hP : ∀ p ∈ primeBin R theta,p.Prime) (p : goodPrimes (primeBin R theta) H) : Pattern :=
  ((p.val : ℤ) % (T0 : ℤ), (primeK _ H C0 hP p : ℤ) % (T0 : ℤ),
    (p.val : ℤ) % (T1 : ℤ), (primeM _ H C0 hP p) % (T1 : ℤ))

noncomputable def event (R theta : ℝ) (H T0 T1 : ℕ) (C0 : ℤ)
    (hP : ∀ p ∈ primeBin R theta,p.Prime) (F : Finset Pattern) :
    Finset (goodPrimes (primeBin R theta) H) := by
  classical
  exact Finset.univ.filter (fun p => shape R theta H T0 T1 C0 hP p ∈ F)

theorem eq1961_pair_mem (R theta : ℝ) (H T0 T1 : ℕ) (C0 : ℤ)
    (hR : 1 < R) (ht : 0 < theta) (hH : 0 < H)
    (hP : ∀ p ∈ primeBin R theta,p.Prime) (p : goodPrimes (primeBin R theta) H)
    (i : Fin (blockCount C0 R theta H)) (hi : p.val ∈ blockPrimes C0 R theta H i) :
    let v := shape R theta H T0 T1 C0 hP p
    ((p.val : ℤ),primeM _ H C0 hP p) ∈ primePairs H T0 T1 C0
      v.2.1 v.1 v.2.2.1 v.2.2.2 (blockLeft C0 R theta H i) (blockRight C0 R theta H i)
      (coordinateLower C0 R theta H i) (coordinateUpper C0 R theta H i) false true true false (cutoff R) := by
  dsimp only
  have hR0 : 0 < R := by linarith
  have hpmem := (Finset.mem_filter.mp p.property).1
  have hpr := hP p.val hpmem
  let : NeZero p.val := ⟨hpr.ne_zero⟩
  have hb := (mem_blockPrimes C0 R theta H i p hR0 ht).mp hi
  have hm := (actual_m0_block_interval C0 R theta H i p hR0 ht hH
    (Finset.mem_filter.mp p.property).2 hi).1
  have hbig := ((mem_primeBin hR0.le ht.le p.val).mp hpmem).2.1
  have hcut : cutoff R < R := by
    simpa only [cutoff,Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt hR (show (1:ℝ)/4800240 < 1 by norm_num)
  have hmod (x n : ℤ) : Int.ModEq n x (x%n) := by simp [Int.ModEq]
  let k : ℤ := primeK _ H C0 hP p
  have hmul : Int.ModEq ((H*T0 : ℕ) : ℤ) ((p.val:ℤ)*primeM _ H C0 hP p)
      (C0+(H:ℤ)*(k%(T0:ℤ))) := by
    rw [primeMK_identity,Int.modEq_iff_dvd]
    obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.mp (hmod k (T0:ℤ))
    use a
    push_cast
    change C0+(H:ℤ)*(k%(T0:ℤ)) - (C0+(H:ℤ)*k) = _
    linear_combination (H:ℤ)*ha
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
    · exact (mem_open_closed_integer_interval _ _ _).mpr (by exact_mod_cast hb.2)
    · exact (mem_closed_open_integer_interval _ _ _).mpr hm
    · simp only [Nat.cast_one,one_dvd,true_and]
      exact ⟨hmod (p.val:ℤ) T0,hmod (p.val:ℤ) T1,hmod (primeM _ H C0 hP p) T1,hmul⟩
  · simpa only [Int.natAbs_natCast] using And.intro hpr (hcut.trans hbig)

/-- All four coordinates in their canonical nonnegative integer representatives.
No residue conditions inside the pattern space beyond the two required units. -/
def residues (T : ℕ) : Finset ℤ := (Finset.range T).map ⟨(Nat.cast : ℕ → ℤ),Int.ofNat_injective⟩
def units (T : ℕ) : Finset ℤ :=
  ((Finset.range T).filter fun p => p.Coprime T).map ⟨(Nat.cast : ℕ → ℤ),Int.ofNat_injective⟩
def allPatterns (T0 T1 : ℕ) : Finset Pattern :=
  (units T0).product ((residues T0).product ((units T1).product (residues T1)))

theorem units_card (T : ℕ) : (units T).card = T.totient := by
  simp only [units,Finset.card_map,Nat.totient_eq_card_coprime,Nat.coprime_comm]
theorem allPatterns_card (T0 T1 : ℕ) : (allPatterns T0 T1).card = patternCard T0 T1 := by
  simp only [allPatterns,Finset.product_eq_sprod,Finset.card_product,units_card,residues,Finset.card_map,Finset.card_range,patternCard]
  ring

theorem allPatterns_units (T0 T1 : ℕ) {v : Pattern} (hv : v ∈ allPatterns T0 T1) :
    Int.gcd v.1 (T0:ℤ)=1 ∧ Int.gcd v.2.2.1 (T1:ℤ)=1 := by
  have h (T : ℕ) (a : ℤ) (ha : a ∈ units T) : Int.gcd a (T:ℤ) = 1 := by
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
    exact (Finset.mem_filter.mp hb).2
  have hv' := Finset.mem_product.mp hv
  exact ⟨h _ _ hv'.1,h _ _ (Finset.mem_product.mp (Finset.mem_product.mp hv'.2).2).1⟩

/-- A true sum over the ORIGINAL prime bin, automatically partitioned into disjoint source
blocks and sparse modulus patterns. No replacement of the selected sample by all primes up to
one cutoff. Both the main and error terms charge only the selected pattern count. -/
theorem eq1962_source_event :
    ∃ C R0 : ℝ, 0 < C ∧ 1 < R0 ∧
      ∀ R : ℝ, R0 ≤ R → ∀ theta : ℝ, 0 < theta → theta ≤ 1 →
      ∀ H T0 T1 : ℕ, 2 ≤ H → 0 < T0 → 0 < T1 →
      Squarefree T0 → (∀ t : ℕ, t.Prime → t ∣ T0 → t ∣ H) →
      T1.Coprime (H*T0) → R^((4:ℝ)/5) ≤ ((H*T0:ℕ):ℝ) →
      ((H*T0:ℕ):ℝ) ≤ R^((101:ℝ)/100) → (T0:ℝ) ≤ R^((1:ℝ)/100) →
      ∀ C0 : ℤ, Int.gcd C0 (H:ℤ) = 1 →
      ∀ (hP : ∀ p ∈ primeBin R theta,p.Prime) (F : Finset Pattern),
      (∀ v ∈ F, Int.gcd v.1 (T0:ℤ)=1 ∧ Int.gcd v.2.2.1 (T1:ℤ)=1) →
      ((event R theta H T0 T1 C0 hP F).card : ℝ) ≤
         (F.card:ℝ)*(C*(theta*R)/((patternCard T0 T1:ℝ)*Real.log R) +
         (blockCount C0 R theta H:ℝ)*((3/2)*R^((9:ℝ)/10))) := by
  classical
  obtain ⟨C,R0,hC,hR0,hrect⟩ := Eq1962UniformRectangle.uniform_rectangle
  refine ⟨C,R0,hC,hR0,?_⟩
  intro R hR theta ht ht1 H T0 T1 hH hT0 hT1 hsf hs hc hnl hnh htb C0 hC0 hP F hFu
  have hR1 := hR0.trans_le hR
  have hRp : 0 < R := by linarith
  have hHp : 0 < H := by omega
  let A := event R theta H T0 T1 C0 hP F
  let f (p : goodPrimes (primeBin R theta) H) :=
    (actualBlockIndex R theta H C0 hRp ht p, shape R theta H T0 T1 C0 hP p)
  let S : Finset (Fin (blockCount C0 R theta H) × Pattern) := Finset.univ.product F
  have maps : (A : Set _).MapsTo f (S : Set _) := by
    intro p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩
  have hfib (i : Fin (blockCount C0 R theta H)) (v : Pattern) (hv : v ∈ F) :
      ((A.filter (fun p => f p = (i,v))).card : ℝ) ≤
        C*(blockRight C0 R theta H i-blockLeft C0 R theta H i) /
        ((patternCard T0 T1:ℝ)*Real.log R)+(3/2)*R^((9:ℝ)/10) := by
    have hb := actual_block_rectangle_bounds R theta H C0 hRp ht ht1 hHp i
    have hu := hFu v hv
    have hr := hrect R hR H T0 T1 hH hT0 hT1 hsf hs hc hnl hnh htb
      C0 v.2.1 v.1 v.2.2.1 v.2.2.2 hC0 hu.1 hu.2
      _ _ _ _ hb.1 hb.2.2.1 hb.2.1 (by linarith [hb.2.2.2] : coordinateUpper C0 R theta H i-coordinateLower C0 R theta H i ≤ 3*(H:ℝ))
      false true true false
    apply le_trans _ hr
    exact_mod_cast (show (A.filter (fun p => f p = (i,v))).card ≤ _ from by
      apply Finset.card_le_card_of_injOn (fun p => ((p.val:ℤ),primeM _ H C0 hP p))
      · intro p hp
        have he := (Finset.mem_filter.mp hp).2
        have he1 := congrArg Prod.fst he
        have he2 := congrArg Prod.snd he
        change actualBlockIndex R theta H C0 hRp ht p = i at he1
        change shape R theta H T0 T1 C0 hP p = v at he2
        have hin := eq1961_pair_mem R theta H T0 T1 C0 hR1 ht hHp hP p i
          ((actualBlockIndex_eq_iff _ _ _ _ _ _ _ _).mp he1)
        dsimp only at hin
        rw [he2] at hin
        exact hin
      · intro p _ q _ he
        exact original_prime_pair_injective _ H C0 hP he)
  change (A.card:ℝ) ≤ _
  rw [Finset.card_eq_sum_card_fiberwise maps]
  simp only [S,Finset.product_eq_sprod,Finset.sum_product,Nat.cast_sum]
  calc
    _ ≤ ∑ i : Fin (blockCount C0 R theta H), ∑ _v ∈ F,
          (C*(blockRight C0 R theta H i-blockLeft C0 R theta H i) /
          ((patternCard T0 T1:ℝ)*Real.log R)+(3/2)*R^((9:ℝ)/10)) := by
            exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun v hv => hfib i v hv))
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_const,nsmul_eq_mul]
      congr 1
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      congr 1
      calc
        _ = C/((patternCard T0 T1:ℝ)*Real.log R) * ∑ i : Fin (blockCount C0 R theta H),
            (blockRight C0 R theta H i-blockLeft C0 R theta H i) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              ring
        _ = _ := by rw [block_width_sum];ring

#print axioms eq1961_pair_mem
#print axioms eq1962_source_event
end DotJac20261227.Eq1962SparsePattern