import DotJac20261227.Eq1916ActualCover
import DotJac20261227.Eq1916OriginalUnion
import DotJac20261227.Eq1916OddWindow
import DotJac20261227.Eq1916Scales
namespace DotJac20261227.Eq1916OriginalMass
open Set Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal ProbabilityTheory BigOperators
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open FiniteHistoryTransport FinitePathMeasures TransitionKernels FinitePathGeometry
open HarmonicWeightKernel ArrivalKernelGeometry RegeneratingInverseBands InvariantInverseWeights DerivativeWeights
open Erdos970Dependency.MarkedVisits Eq1916PrefixTail Eq1916WeightedCut Eq1916WeightedUnion
open Eq1916AllFields Eq1908OriginalGrid Eq1916OriginalLabels Eq1916WordRows Eq1916OriginalUnion
open Eq1916ActualCover Eq1906PinnedWeights Eq1916Scales
noncomputable section

def firstPair (s:State):ℕ:=Sum.elim (fun _=>1) (fun _=>0) s
def rootRange (s:State):Prop:=stateRatio s ≤ 3 ∧
  (if evenFlag s then (199/100:ℝ) ≤ stateRatio s else (99/100:ℝ) ≤ stateRatio s)

/-- Both legitimate starting parities, with a common fixed power saving on
the actual closed no-mark finite history under the genuine cost kernel. -/
theorem either_root_power (a b c:ℝ) (hab:a<b) (hbc:b<c) :
    ∃κ M:ℝ,0<κ ∧ 0<M ∧ ∀w:ℝ,1 ≤ w → Real.log 10 ≤ (b-a)*Real.log w → ∀r:ℝ,w^c ≤ r → ∀s:State,rootRange s → ∀ (j:ℕ) (ell:ℝ),ell<2*w^a → finitePathMeasure s j (closedNoHitEvent (firstPair s) j r (w^a) (w^b) ell) ≤ ENNReal.ofReal (M*w^(-κ)) := by
  obtain ⟨ke,Me,hke,hMe,he⟩:=Eq1916FiniteWindow.finite_closed_nohit_power 3 a b c hab hbc
  obtain ⟨ko,Mo,hko,hMo,ho⟩:=Eq1916OddWindow.odd_closed_power a b c hab hbc
  let κ:=min ke ko
  refine ⟨κ,Me+Mo,lt_min hke hko,by linarith,?_⟩
  intro w hw hwidth r hr s hs j ell hell
  rcases s with e|o
  · have hwPow:w^(-ke) ≤ w^(-κ):=Real.rpow_le_rpow_of_exponent_le hw (neg_le_neg (min_le_left _ _))
    exact (he w hw hwidth r hr e hs.1 j ell hell).trans (ENNReal.ofReal_le_ofReal
      (by nlinarith [mul_le_mul_of_nonneg_left hwPow hMe.le,Real.rpow_nonneg (by linarith : 0 ≤ w) (-κ)]))
  · have hwPow:w^(-ko) ≤ w^(-κ):=Real.rpow_le_rpow_of_exponent_le hw (neg_le_neg (min_le_right _ _))
    exact (ho w hw hwidth r hr o hs.1 j ell hell).trans (ENNReal.ofReal_le_ofReal
      (by nlinarith [mul_le_mul_of_nonneg_left hwPow hMo.le,Real.rpow_nonneg (by linarith : 0 ≤ w) (-κ)]))

def coefficient (T r K S:ℝ) (N:ℕ):ℝ :=
  (upperWeight/lowerWeight T)*((4*(N:ℝ)+1)*(K/r)^2*S)

lemma coefficient_nonneg (T r K S:ℝ) (N:ℕ) (hS:0 ≤ S):0 ≤ coefficient T r K S N := by
  have hu:0 ≤ upperWeight:=by
    unfold upperWeight
    exact (phiEven_pos (by norm_num : (1:ℝ)<199/100)).le.trans (le_max_left _ _)
  exact mul_nonneg (div_nonneg hu (lowerWeight_pos _).le)
    (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hS)

/-- (1916) for one fixed original path length. In particular, the bound
retains the square physical-radius ratio; there is no unweighted
conditional probability in place of the sum of actual 1/d. -/
theorem actual_length_mass {δ al bl a b c:ℝ} (hδ:0<δ) (hδal:δ<al) (halb:al<bl)
    (hba:bl<a) (hab:a<b) (hbc:b<c) (hc:c<1) :
    ∃κ M T:ℝ,0<κ ∧ 0<M ∧ 0<T ∧ ∀ᶠ w:ℝ in atTop,
      ∀ R:ℝ, ∀ s:State,rootRange s → w^c ≤ R+w^(-8:ℝ) → B w ≤ (R+w^(-8:ℝ))/stateRatio s → ∀ n:ℕ,n ≤ N w → (∑d ∈ actualProducts w (D δ w) R (w^(-10:ℝ)) (K δ w) (w^a) (w^b) (bit s) n,1/(d:ℝ)) ≤ Real.exp (101/w)*(n+1:ℕ)*
        coefficient T (R+w^(-8:ℝ)) (K δ w+w^(-8:ℝ)) (S w) (N w)*
        (M*w^(-κ)) := by
  have hδ1:δ<1:=hδal.trans (halb.trans (hba.trans (hab.trans (hbc.trans hc))))
  obtain ⟨T,hT,hband⟩:=paper_bands hδ hδal halb hba hab hbc hc
  obtain ⟨κ,M,hκ,hM,hq⟩:=either_root_power a b c hab hbc
  refine ⟨κ,M,T,hκ,hM,hT,?_⟩
  filter_upwards [hband,actual_missed_mass hδ hδ1,gap_eventually hδ1] with w hband hm hg
  obtain ⟨hw,hv,hD,hend,hbLo,hbcR,_,hbudget,hwidth,hwin⟩:=hband
  intro R s hs hr hinit n hn
  let r:=R+w^(-8:ℝ)
  let ell:ℝ:=0
  let A (j:Fin (n+1)):=compactMiss (firstPair s) j.val r (w^a) (w^b) ell T
  let E:=allMiss (w:=w) (D:=D δ w) R (w^(-10:ℝ)) (K δ w) (w^a) (w^b) (Real.log r) (bit s) n
  let root:Hist CostState 0:=fun _=>(s,0)
  change 1 ≤ Real.log w at hv
  have hw1:1<w:=by linarith
  have hw0:0<w:=zero_lt_one.trans hw1
  have hr0:0<r:=(Real.rpow_pos_of_pos hw0 _).trans_le hr
  have hlo:=Real.rpow_pos_of_pos hw0 a
  have hhi:=Real.rpow_pos_of_pos hw0 b
  have hS:1 ≤ S w:=by unfold S v; nlinarith [sq_nonneg (Real.log w-1)]
  have hnc:(n:ℝ) ≤ N w:=by exact_mod_cast hn
  have hX:2+(n:ℝ)/T<Real.log (w^bl)-Real.log (w^al):=
    (add_le_add le_rfl (div_le_div_of_nonneg_right hnc hT.le)).trans_lt hwidth
  have hA (j:Fin (n+1)):MeasurableSet (A j):=compact_miss_meas _ _ _ _ _ _ _
  have hC (j:Fin (n+1)) (h:Hist CostState j.val) (hh:h ∈ A j):_:=hh.2
  have hQ (j:Fin (n+1)):finitePathMeasure s j.val (A j) ≤ ENNReal.ofReal (M*w^(-κ)):=
    (measure_mono (show A j⊆closedNoHitEvent (firstPair s) j.val r (w^a) (w^b) ell from inter_subset_left)).trans
      (hq w hw1.le hwin r hr s hs j.val ell (by dsimp [ell]; positivity))
  have hcov:=actual_cover (ell:=ell) hw hv hg hD hlo hhi hT
    (Real.rpow_pos_of_pos hw0 al) (Real.rpow_pos_of_pos hw0 bl) hbLo hend hbudget hn
    hX s r hr0 rfl (hbcR.trans hr) (firstPair s)
  have hvBound:=weighted_union s r (K δ w+w^(-8:ℝ)) (S w) T hr0 hS hs.2 n (N w) hn A hA hC
    (ENNReal.ofReal (M*w^(-κ))) hQ E hcov
  have hRootGap:gapValue (Real.log r) (last 0 root)=r:=by
    change Real.exp (Real.log r-0)=r; simp [Real.exp_log hr0]
  have hRootExp:B w ≤ currentExponent (Real.log r) (last 0 root):=by
    unfold currentExponent
    rw [hRootGap]; exact hinit
  change pathKernel harmonicKernel n root (unionLabels (w:=w) (D:=D δ w) R (w^(-10:ℝ)) (K δ w)
    (w^a) (w^b) (Real.log r) (bit s) n) ≤ _ at hvBound
  have hUnion:=union_mass (w:=w) (D:=D δ w) (R:=R) (K:=K δ w) (lo:=w^a) (hi:=w^b) (n:=n)
    hw hv hg hD hn (bit s) (Real.log r) root hRootGap hRootExp rfl
  rw [hUnion] at hvBound
  let L:=missedLabels w (D δ w) R (w^(-10:ℝ)) (K δ w) (w^a) (w^b) (bit s) n
  let F:ℝ:=∑u ∈ L,∏j, (Real.log (upper w (D δ w) (u j))-Real.log (repr u j))
  let C:=coefficient T r (K δ w+w^(-8:ℝ)) (S w) (N w)
  let Q:=M*w^(-κ)
  have hC':0 ≤ C:=coefficient_nonneg _ _ _ _ _ (by linarith : 0 ≤ S w)
  have hQ':0 ≤ Q:=mul_nonneg hM.le (Real.rpow_pos_of_pos hw0 _).le
  have hF':0≤F:=by
    dsimp only [F]
    apply Finset.sum_nonneg
    intro u hu
    apply Finset.prod_nonneg
    intro j hj
    have hcj:=cells_fit (D:=D δ w) hw1 hg (u j)
    exact sub_nonneg.mpr (Real.log_le_log ((zero_lt_one.trans_le hD).trans_le hcj.1) hcj.2.1)
  change ENNReal.ofReal F ≤ (n+1:ℕ)*(ENNReal.ofReal C*ENNReal.ofReal Q) at hvBound
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul hC',←ENNReal.ofReal_mul (by positivity : 0 ≤ ((n+1:ℕ):ℝ))] at hvBound
  have hreal:F ≤ (n+1:ℕ)*(C*Q):=by
    have hto:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hvBound
    simpa only [ENNReal.toReal_ofReal hF',ENNReal.toReal_ofReal (by positivity : 0 ≤ ((n+1:ℕ):ℝ)*(C*Q))] using hto
  refine (hm R (K δ w) (w^a) (w^b) (bit s) n hn).trans ?_
  change Real.exp (101/w)*F ≤ _
  calc
    _ ≤ Real.exp (101/w)*((n+1:ℕ)*(C*Q)):=mul_le_mul_of_nonneg_left hreal (Real.exp_pos _).le
    _ = _:=by dsimp [C,Q,r];ring
end
end DotJac20261227.Eq1916OriginalMass









