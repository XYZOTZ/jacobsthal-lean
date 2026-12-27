import DotJac20261227.DayThinDetection231
import DotJac20261227.DayCanonicalCommonScale1951
import DotJac20261227.Eq1946ActualSchemeFinite
import DotJac20261227.Eq1939SourceVariance

open Finset Real Filter JacobsthalQueue.Cell JacobsthalQueue.FinalBridge226
open scoped BigOperators Topology
namespace DotJac20261227.DayLiteralRoot1951
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open BuchstabBridge LinearSieveFunctions NormalizedDeficits
open DotJac20261227.DayThinLayer231 DotJac20261227.DayThinTestingState231
open DotJac20261227.DayTestingRecurrenceCore231 DotJac20261227.DayThinObservables231
open DotJac20261227.DayOuterModel170 DotJac20261227.DayOuter1893
open DotJac20261227.DayActualMesh170 DotJac20261227.DayThinCutoffs170
open DotJac20261227.DayRootAssembly170 DotJac20261227.DayGenuineRoot170
open DotJac20261227.DaySourceGrid170 DotJac20261227.DayLossScale170
open DotJac20261227.DayThinDetection231
open DotJac20261227.Eq1946ActualSchemeFinite (smallPrimes)
open ProgressionSmallSieve DotJac20261227.DayCommonJ1951 DotJac20261227.Eq1916WordRows
noncomputable section
open Classical

/-- Literal zero-based root count on the true union of small and testing
primes, expressed in the same integer interval used in (1951). -/
theorem root_count (J:ℕ) (low Q:Finset ℕ) (a:ℕ→ℤ):
    (zeroNode J ∅ low Q a).card=(avoidInterval 0 J (low∪Q) a).card:=by
  let emb:ℕ↪ℤ:=⟨Int.ofNat,fun _ _ h=>Int.ofNat_inj.mp h⟩
  have he:(zeroNode J ∅ low Q a).map emb=avoidInterval 0 J (low∪Q) a:=by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩:=mem_map.mp hx
      simp only [zeroNode,zeroBase,mem_filter,mem_range,notMem_empty,false_implies] at hj
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by change 0≤(j:ℤ);omega,?_⟩,?_⟩
      · change (j:ℤ)<0+(J:ℤ)
        omega
      · intro p hp
        rcases mem_union.mp hp with hp|hp
        · exact hj.1.2.2 p hp
        · exact hj.2 p hp
    · intro hx
      obtain ⟨hi,ha⟩:=mem_filter.mp hx
      obtain ⟨hx0,hxJ⟩:=mem_Ico.mp hi
      let j:=x.toNat
      have hj:(j:ℤ)=x:=Int.toNat_of_nonneg hx0
      refine mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,by simp,?_⟩,?_⟩,hj⟩
      · exact_mod_cast (show (j:ℤ)<J by rw [hj];simpa using hxJ)
      · intro p hp
        rw [hj]
        exact ha p (mem_union_left _ hp)
      · intro p hp
        rw [hj]
        exact ha p (mem_union_right _ hp)
  rw [←he,card_map]

lemma V_eq_product (u:ℝ):V u=productV (Nat.primesLE ⌊u⌋₊):=by
  unfold V productV
  simp only [one_div]

lemma root_mass (J:ℕ) (w:ℝ):
    DotJac20261227.Eq1939SourceVariance.mass J (smallPrimes w)=(J:ℝ)*V (w/(log w)^12):=by
  unfold DotJac20261227.Eq1939SourceVariance.mass smallPrimes V
  simp only [one_div]

lemma literal_root_beta (w δ:ℝ):
    beta E (log w) (cutoffLow w)=1/(E*log w*V (w/(log w)^12)) ∧
      beta E (log w) (Nat.primesLE ⌊w^(w^δ)⌋₊)=DotJac20261227.DayThinActualRetention230.cutoffBeta w δ:=by
  unfold cutoffLow beta DotJac20261227.DayThinActualRetention230.cutoffBeta
  rw [V_eq_product,V_eq_product]
  exact ⟨rfl,rfl⟩

/-- Exact normalization of the source (1951) signed common-interval
deviation to the literal root of Lemma231. No count or probability
comparison is substituted for equality. -/
theorem literal_root_discrepancy
    {w δ:ℝ} (hw:1<w) (hv:1≤log w) (hδ:0≤δ)
    (J:ℕ) (hJ:0<J) (R:ℝ) (e:Bool) (a:ℕ→ℤ):
    let u:=w/(log w)^12
    let P:=Nat.primesLE ⌊w^(w^δ)⌋₊
    let M:=(J:ℝ)*V u
    zList J w δ R M e a []/M=
      signed e (((avoidInterval 0 J P a).card:ℝ)/M-
        C (1/(E*log w*V u)) (kindF e) R (beta E (log w) P)):=by
  dsimp only
  let u:=w/(log w)^12
  let P:=Nat.primesLE ⌊w^(w^δ)⌋₊
  let M:ℝ:=(J:ℝ)*V u
  have hM:0<M:=by
    change 0<(J:ℝ)*V (w/(log w)^12)
    rw [←root_mass]
    unfold DotJac20261227.Eq1939SourceVariance.mass smallPrimes
    apply mul_pos (by exact_mod_cast hJ)
    apply prod_pos
    intro p hp
    have hprime:= (Nat.mem_primesLE.mp hp).2
    have hh:(1:ℝ)<p:=by exact_mod_cast hprime.one_lt
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hh)
  have hcover:cutoffLow w∪available w δ []=P:=by
    rw [show available w δ []=DotJac20261227.DayThinRates230.testP w δ from by simp [available],
      testP_eq_outer]
    exact DayThinCutoffs170.cover (low_le_upper hw hv hδ)
  have hn:node J ∅ (cutoffLow w) (available w δ []) (shifted a)=((avoidInterval 0 J P a).card:ℝ):=by
    rw [node_shift,root_count,hcover]
  unfold zList discrepancy ref stateRef
  simp only [List.toFinset_nil,bitAt,List.length_nil,Finset.sum_empty,sub_zero,mass,prod_empty,div_one]
  rw [hn,hcover,(literal_root_beta w δ).1]
  change signed e (((avoidInterval 0 J P a).card:ℝ)-M*C (1/(E*log w*V u)) (kindF e) R (beta E (log w) P))/M = signed e (((avoidInterval 0 J P a).card:ℝ)/M-C (1/(E*log w*V u)) (kindF e) R (beta E (log w) P))
  cases e <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true] <;> field_simp [hM.ne']

#print axioms root_count
#print axioms root_mass
#print axioms literal_root_beta
#print axioms literal_root_discrepancy
end
end DotJac20261227.DayLiteralRoot1951