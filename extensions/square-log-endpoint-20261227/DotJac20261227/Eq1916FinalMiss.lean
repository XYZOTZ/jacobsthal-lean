import DotJac20261227.Eq1916OriginalMass
import DotJac20261227.Eq1916TrueLeaves
namespace DotJac20261227.Eq1916FinalMiss
open Set Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal ProbabilityTheory BigOperators
open OAI.Erdos970.NumberTheoryLean
open FiniteHistoryTransport FinitePathMeasures TransitionKernels FinitePathGeometry DerivativeWeights
open Eq1906PinnedWeights Eq1916OriginalLabels Eq1916OriginalMass Eq1916Scales Eq1916TrueLeaves
open Eq1908OriginalGrid Eq1916WordRows
noncomputable section

def missedSum (w δ R a b:ℝ) (s:State):ℝ :=
  ∑n ∈ Finset.range (N w+1),∑d ∈ actualProducts w (D δ w) R (w^(-10:ℝ))
    (K δ w) (w^a) (w^b) (bit s) n,1/(d:ℝ)

/-- Exact raw 1/d missed-label bound summed over the whole original finite
length horizon. The compact-cut union and outer length union are both paid,
and all log powers are absorbed by a smaller fixed positive exponent. -/
theorem original_total_missed {δ al bl a b c:ℝ} (hδ:0<δ) (hδal:δ<al) (halb:al<bl)
    (hba:bl<a) (hab:a<b) (hbc:b<c) (hc:c<1) :
    ∃ε:ℝ,0<ε ∧ ∀ᶠ w:ℝ in atTop,
      ∀ R:ℝ,∀ s:State,rootRange s → w^c ≤ R+w^(-8:ℝ) → B w/2 ≤ R+w^(-8:ℝ) → B w ≤ (R+w^(-8:ℝ))/stateRatio s → missedSum w δ R a b s ≤ (D δ w/B w)^2*w^(-ε) := by
  obtain ⟨κ,M,T,hκ,hM,hT,hm⟩:=actual_length_mass hδ hδal halb hba hab hbc hc
  obtain ⟨T',_,hs⟩:=paper_bands hδ hδal halb hba hab hbc hc
  let U:=upperWeight/lowerWeight T
  have hU:0 ≤ U:=div_nonneg ((phiEven_pos (by norm_num : (1:ℝ)<199/100)).le.trans (le_max_left _ _))
    (lowerWeight_pos T).le
  let C:=Real.exp 1 * (102:ℝ)^2 * U * 405 * 16 * 2 * M
  have hC:0 ≤ C:=by dsimp [C]; positivity
  refine ⟨κ/2,by linarith,?_⟩
  filter_upwards [hm,hs,absorb_log_power hκ 9 C hC] with w hm hs habs
  obtain ⟨hw,hv,hD,_,_,_,_,hbudget,_,_⟩:=hs
  intro R s hs hr hR hi
  let r:=R+w^(-8:ℝ)
  let b0:=B w
  let D0:=D δ w
  let v0:=v w
  let N0:=N w
  let K0:=K δ w+w^(-8:ℝ)
  let S0:=S w
  let Q:=M*w^(-κ)
  have hw0:0<w:=by linarith
  have hv0:0<v0:=by linarith
  have hB:0<b0:=div_pos hw0 hv0
  have hR0:0<r:= (show 0<b0/2 by positivity).trans_le hR
  have hD0:0<D0:=by linarith
  have hK0:0 ≤ K0:=by dsimp [K0,K,D,v]; positivity
  have hS0:0 ≤ S0:=by dsimp [S0,S,v]; positivity
  have hQ:0 ≤ Q:=mul_nonneg hM.le (Real.rpow_pos_of_pos hw0 _).le
  have hN:(N0:ℝ)<100*v0+1:=Nat.ceil_lt_add_one (by positivity)
  have hN1:((N0+1:ℕ):ℝ) ≤ 102*v0:=by push_cast;linarith
  have hN2:4*(N0:ℝ)+1 ≤ 405*v0:=by linarith
  have hK:K0 ≤ 2*D0*v0^2:=by
    change K0 ≤ (2*v0^2)*D0 at hbudget
    linarith [mul_comm (2*v0^2) D0]
  have hrK:K0/r ≤ 4*(D0/b0)*v0^2:=by
    calc
      _ ≤ (2*D0*v0^2)/r:=div_le_div_of_nonneg_right hK hR0.le
      _ ≤ (2*D0*v0^2)/(b0/2):=div_le_div_of_nonneg_left (by positivity) (by positivity) hR
      _ = _:=by field_simp [hB.ne'];ring
  have hrK0:0 ≤ K0/r:=div_nonneg hK0 hR0.le
  have hrKsq:(K0/r)^2 ≤ (4*(D0/b0)*v0^2)^2:=by gcongr
  have hExp:Real.exp (101/w) ≤ Real.exp 1:=Real.exp_le_exp.mpr ((div_le_one hw0).mpr (by linarith))
  have hcoef:coefficient T r K0 S0 N0 ≤ U*((405*v0)*(4*(D0/b0)*v0^2)^2*S0):=by
    unfold coefficient
    gcongr
  have hcoef0:0 ≤ coefficient T r K0 S0 N0:=coefficient_nonneg _ _ _ _ _ hS0
  have hsum:missedSum w δ R a b s ≤ Real.exp (101/w)*((N0+1:ℕ):ℝ)^2*coefficient T r K0 S0 N0*Q:=by
    unfold missedSum
    change (∑ n ∈ Finset.range (N0+1),∑d ∈ actualProducts w D0 R (w^(-10:ℝ)) (K δ w)
      (w^a) (w^b) (bit s) n,1/(d:ℝ)) ≤ _
    calc
      _ ≤ ∑ _n ∈ Finset.range (N0+1),Real.exp (101/w)*((N0+1:ℕ):ℝ)*coefficient T r K0 S0 N0*Q:=by
        apply Finset.sum_le_sum
        intro n hn
        have hnN:n ≤ N0:=Nat.lt_succ_iff.mp (mem_range.mp hn)
        have hu:=hm R s hs hr hi n hnN
        dsimp only [r,K0,S0,N0,Q]
        refine hu.trans ?_
        gcongr
      _ = _:=by simp only [sum_const,card_range,nsmul_eq_mul];ring
  calc
    _ ≤ Real.exp 1*(102*v0)^2*(U*((405*v0)*(4*(D0/b0)*v0^2)^2*S0))*Q:=by
      refine hsum.trans ?_
      gcongr
    _ = (D0/b0)^2*(C*v0^9*w^(-κ)):=by dsimp [C,Q,S0,S,v0,v];ring
    _ ≤ (D0/b0)^2*w^(-κ/2):=mul_le_mul_of_nonneg_left habs (sq_nonneg _)
    _ = _:=by dsimp only [D0,b0]; rw [show -κ/2=-(κ/2) by ring]

/-- The original terminal trace family is an honest subset of the
full missed-label upper envelope, even though the latter omits the
firstness constraint. No equality-of-selectors claim is used. -/
theorem true_terminal_trace_missed {δ al bl a b c:ℝ} (hδ:0<δ) (hδal:δ<al) (halb:al<bl)
    (hba:bl<a) (hab:a<b) (hbc:b<c) (hc:c<1) :
    ∃ε:ℝ,0<ε ∧ ∀ᶠ w:ℝ in atTop,
      ∀R:ℝ,∀s:State,rootRange s → w^c ≤ R+w^(-8:ℝ) → B w/2 ≤ R+w^(-8:ℝ) → B w ≤ (R+w^(-8:ℝ))/stateRatio s → ∀ L:ℕ → Finset ℕ,
        (∀ n ≤ N w,∀d ∈ L n,
          ∃f:Fin n → ℕ,∃u:Word w (D δ w) n,∃r:ℕ → ℝ,∃e:ℕ → Bool,
            Leaf f u R (w^(-10:ℝ)) (K δ w) (w^a) (w^b) (bit s) r e ∧ d=∏j,f j) → (∑n ∈ Finset.range (N w+1),∑d ∈ L n,1/(d:ℝ)) ≤ (D δ w/B w)^2*w^(-ε) := by
  obtain ⟨ε,hε,h⟩:=original_total_missed hδ hδal halb hba hab hbc hc
  have hδ1:δ<1:=hδal.trans (halb.trans (hba.trans (hab.trans (hbc.trans hc))))
  refine ⟨ε,hε,?_⟩
  filter_upwards [h,gap_eventually hδ1,eventually_gt_atTop (1:ℝ)] with w h hg hw
  intro R s hs hr hR hi L hL
  refine le_trans ?_ (h R s hs hr hR hi)
  unfold missedSum
  apply Finset.sum_le_sum
  intro n hn
  exact true_leaf_sum_le hw hg (bit s) n (L n) (hL n (Nat.lt_succ_iff.mp (mem_range.mp hn)))
end
end DotJac20261227.Eq1916FinalMiss




