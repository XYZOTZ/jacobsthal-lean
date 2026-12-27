import DotJac20261227.Eq1946ActualSchemeCandidateClosure
import DotJac20261227.Eq1946ActualSchemeMarkedRateFinal

/-! §177.4 final genuine record suppression and global scalar closure.
The only retained arithmetic input is the relaxed positive-power actual table coverage
of Lemma 233: the uncovered marked pairs have reciprocal proportion w^-5.
All rational record and marked-weight transport is proved here. -/
namespace DotJac20261227.Eq1946ActualSchemeCandidateFive
open Finset Filter Real
open scoped Topology BigOperators Classical
open DotJac20261227.Eq1946ActualSchemeCoveredBox DotJac20261227.Eq1946ActualSchemePairExact
open DotJac20261227.Eq1946ActualSchemeMarkedTransport DotJac20261227.Eq1946ActualSchemeBoxTransport
open DotJac20261227.Eq1946ActualSchemeMarkedRateFinal
open DotJac20261227.Eq1911AllTerminal
open DotJac20261227.DayCanonicalFinalOnlyMarked177 DotJac20261227.DayCanonicalFinalCore177
open DotJac20261227.MorningStopTrace177 DotJac20261227.MorningStopScales177
open DotJac20261227.MorningStopCertifiedPath177
open DotJac20261227.DayCanonicalCriticalActual170 DotJac20261227.DayGenuineRoot170
open JacobsthalQueue.FinalBridge226
noncomputable section
set_option maxHeartbeats 4000000

open DotJac20261227.Eq1946ActualSchemeCandidateClosure

/-- Exact arithmetic gap in the actual marked pair family: a common
admissible table, with at most w^67 entries, covers all but w^-5
relative weight of those pairs. The source coverage theorem will
construct this table independently of the individual chosen primes. -/
def CandidateCoverageFive (d lam δ α₁ α₂ α₃:ℝ):Prop :=
  ∀ᶠ z:ℝ in atTop,∀A:ℕ→ℕ,∀n≤⌈100*log (log z)⌉₊,
    ∀u∈terminalLabels (log z) ((log z)^δ) (initial (Yd d z) lam z) ((log z)^(-10:ℝ))
      ((log z)^δ*(log (log z))^2) true n,∀j:Fin n,
      ∃T:Finset Fraction,(T.card:ℝ)≤(log z)^67 ∧
        (∀f∈T,admissible (log z) (cs (log z) δ) (Yd d z) f) ∧
        ∑pq∈uncoveredPairs d lam δ α₁ α₂ α₃ z A u j T,pairWeight pq≤
          (log z)^(-5:ℝ)*(∑pq∈boxPairs u j,pairWeight pq)

/-- Polynomial saving for all real marked-pair boxes from the single
genuine source candidate coverage, using the actual record policy. -/
theorem actual_marked_box_power_five {d lam δ α₁ α₂ α₃:ℝ}
    (hd:0<d) (hδ:0<δ) (hδ1:δ<α₁) (h12:α₁<α₂) (h23:α₂<α₃) (hα:α₃<1)
    (hcover:CandidateCoverageFive d lam δ α₁ α₂ α₃) :
    ∃κ:ℝ,0<κ ∧ ∀ᶠ z:ℝ in atTop,∀A:ℕ→ℕ,∀n≤⌈100*log (log z)⌉₊,
      ∀u∈terminalLabels (log z) ((log z)^δ) (initial (Yd d z) lam z) ((log z)^(-10:ℝ))
        ((log z)^δ*(log (log z))^2) true n,∀j:Fin n,
        ∑pq∈markedPairs d lam δ α₁ α₂ α₃ z A u j,pairWeight pq≤
          (5*(log z)^(-κ))*(∑pq∈boxPairs u j,pairWeight pq) := by
  obtain ⟨c,hc,hcovered⟩:=actual_covered_box_rate (lam:=lam) hd hδ hδ1 h12 h23 hα (actual_Y_le_exp hd)
  let ρ:ℝ:=941/1000
  let κ:=min (1:ℝ) (-c*log ρ)
  have hρ:0<ρ:=by norm_num [ρ]
  have hρ1:ρ<1:=by norm_num [ρ]
  have hκ:0<κ:=lt_min (by norm_num) (by have hh:=log_neg hρ hρ1; nlinarith only [mul_neg_of_pos_of_neg hc hh])
  refine ⟨κ,hκ,?_⟩
  have hsmall:=(isLittleO_log_rpow_rpow_atTop (1:ℝ) (show 0<(1:ℝ) by norm_num)).bound (show 0<(1/200:ℝ) by norm_num)
  filter_upwards [hcovered,hcover,tendsto_log_atTop.eventually hsmall,
    tendsto_log_atTop.eventually_gt_atTop (1:ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (1:ℝ)] with z hcovered hcover hsmall hw hv
  intro A n hn u hu j
  let w:=log z
  let v:=log w
  let W:=∑pq∈boxPairs u j,pairWeight pq
  have hw0:=zero_lt_one.trans hw
  change 1≤v at hv
  have hW:0≤W:=sum_nonneg (fun p _=>by unfold pairWeight;positivity)
  have ha:StrictAnti u:=(terminalLabels_iff.mp hu).1
  obtain ⟨T,hT,hAllowed,hun⟩:=hcover A n hn u hu j
  have hcov:=hcovered A n u ha j T hT hAllowed
  have hvw:v≤w/200:=by
    have hh:v≤(1/200:ℝ)*w:=by
      simpa only [w,v,Real.norm_eq_abs,abs_of_pos hw0,abs_of_nonneg (show 0≤v by linarith),rpow_one] using hsmall
    linarith
  have hnw:(n:ℝ)≤w:=by
    have hn':(n:ℝ)≤(⌈100*v⌉₊:ℝ):=by exact_mod_cast hn
    have hcap:=Nat.ceil_lt_add_one (show 0≤100*v by positivity)
    nlinarith only [hn',hcap,hvw,hv]
  have hwrong:(n:ℝ)*(T.card:ℝ)*(1/w^300)≤1/w^150:=by
    calc
      _≤w*w^67*(1/w^300):=by gcongr
      _=w^68/w^300:=by ring
      _≤_:=by
        apply (div_le_div_iff₀ (pow_pos hw0 _) (pow_pos hw0 _)).mpr
        rw [one_mul,←pow_add]
        exact pow_le_pow_right₀ hw.le (by norm_num)
  have hpow150:1/w^150≤w^(-κ):=by
    rw [show 1/w^150=w^(-150:ℝ) by rw [Real.rpow_neg hw0.le,show (150:ℝ)=(150:ℕ) by norm_num,rpow_natCast,one_div]]
    exact rpow_le_rpow_of_exponent_le hw.le (by linarith only [min_le_left (1:ℝ) (-c*log ρ)])
  have hpow5:w^(-5:ℝ)≤w^(-κ):=
    rpow_le_rpow_of_exponent_le hw.le (by linarith only [min_le_left (1:ℝ) (-c*log ρ)])
  have hpowgeo:w^(c*log ρ)≤w^(-κ):=
    rpow_le_rpow_of_exponent_le hw.le (by linarith only [min_le_right (1:ℝ) (-c*log ρ)])
  have hgeog:ρ⁻¹*w^(c*log ρ)≤2*w^(-κ):=by
    calc
      _≤ρ⁻¹*w^(-κ):=mul_le_mul_of_nonneg_left hpowgeo (inv_nonneg.mpr hρ.le)
      _≤_:=mul_le_mul_of_nonneg_right (by norm_num [ρ]) (rpow_nonneg hw0.le _)
  have hr:1/w^150+ρ⁻¹*w^(c*log ρ)+(n:ℝ)*(T.card:ℝ)*(1/w^300)≤4*w^(-κ):=by
    linarith only [hpow150,hwrong,hgeog]
  have hcov' : ∑pq∈coveredPairs d lam δ α₁ α₂ α₃ z A u j T,pairWeight pq≤4*w^(-κ)*W:=
    hcov.trans (mul_le_mul_of_nonneg_right hr hW)
  have hun' : ∑pq∈uncoveredPairs d lam δ α₁ α₂ α₃ z A u j T,pairWeight pq≤w^(-κ)*W:=
    hun.trans (mul_le_mul_of_nonneg_right hpow5 hW)
  rw [marked_pair_partition d lam δ α₁ α₂ α₃ z A u j T]
  change _≤5*w^(-κ)*W
  linarith only [hcov',hun']

theorem marked_budget_of_coverage_five {d lam δ α₁ α₂ α₃:ℝ}
    (hd:0<d) (hδ:0<δ) (hδ1:δ<α₁) (h12:α₁<α₂) (h23:α₂<α₃) (hα:α₃<1)
    (hcover:CandidateCoverageFive d lam δ α₁ α₂ α₃) :
    MarkedBudget d lam δ α₁ α₂ α₃ := by
  obtain ⟨κ,hκ,hbad⟩:=actual_marked_box_power_five hd hδ hδ1 h12 h23 hα hcover
  exact marked_budget_of_box_power hd hδ (hδ1.trans (h12.trans h23)) hα hκ (by norm_num) hbad


/-- Single exact remaining source estimate at every legitimate manuscript
scale choice. This final gateway tolerates the total w^-6+2 w^-23 loss. -/
def RemainingCandidateCoverageFive : Prop :=
  ∀ d lam δ α₁ α₂ α₃:ℝ,0<d → d<lam → lam<Cstar → 0<δ →
    δ<α₁ → α₁<α₂ → α₂<α₃ → α₃<1 →
    (1/(2*Cstar))*lam<δ-δ^2/2 → CandidateCoverageFive d lam δ α₁ α₂ α₃

theorem positive_below_decimal_of_coverage_five (hcover : RemainingCandidateCoverageFive)
    {c:ℝ} (hc:0<c) (hc':c<1.4994651597155250443) :
    ∀ᶠ k:ℕ in atTop,(JacobsthalResearch.h k:ℝ)≤JacobsthalQueue.squareScale c k := by
  apply positive_below_decimal_of_marked _ hc hc'
  intro d lam δ α₁ α₂ α₃ hd hdl hlC hδ hδ1 h12 h23 h3 hcost
  exact marked_budget_of_coverage_five hd hδ hδ1 h12 h23 h3
    (hcover d lam δ α₁ α₂ α₃ hd hdl hlC hδ hδ1 h12 h23 h3 hcost)
end
end DotJac20261227.Eq1946ActualSchemeCandidateFive
