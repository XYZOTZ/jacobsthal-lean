import OAI.NumberTheory.Jacobsthal.Paths.CanonicalUniformMissingVisit

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal ProbabilityTheory
open OAI.Erdos970 NumberTheoryLean
open FinitePathMeasures TransitionKernels PairedCostProcess PairedCostGrouping
open InitialRegeneration CostReturnLaw RegenerationTails
open Erdos970Dependency.MarkedVisits

namespace JacobsthalResearch.Visit
noncomputable section

def oddHit (s : OddState) (v H : ℝ) := ordinaryMarkedHit v H (s,0) univ

def initialIndex : State → ℕ | .inl _ => 1 | .inr _ => 0

theorem odd_hit_limit (s : OddState) (hs : s.1 ≤ 3) (v H : ℝ) :
    Tendsto (fun N : ℕ => finitePathMeasure (.inr s) N (anyPairHit 0 N v H)) atTop
      (𝓝 (oddHit s v H)) := by
  classical
  let p : RawHistory 0 := fun _ => (.inr s,0)
  have hr : (s, (0:ℝ)) ∈ returnSet := hs
  have hm : canonicalPairVisitKernel 0 v H p univ = oddHit s v H := by
    rw [canonicalPairVisit_mass]
    change consecutiveMarkedHit v H (embedOdd (s,0)) univ = _
    rw [consecutiveMarkedHit_after_regeneration, hitOrReturn, Kernel.piecewise_apply,
      ite_eq_left hr, Kernel.id_apply, lintegral_dirac' _ ((ordinaryMarkedHit v H).measurable_coe MeasurableSet.univ)]
    rfl
  have ht := finite_history_length_exhausts (canonicalPairVisitKernel 0 v H p)
  rw [hm] at ht
  apply ht.congr
  intro N
  rw [← extendFinitePrefix_total N (canonicalPairVisitKernel 0 v H) p,
    canonicalPairVisit_completion, Kernel.restrict_apply' _ _ _ MeasurableSet.univ, univ_inter]
  rfl

theorem odd_closed_nohit_le_failure {r b0 b1 ell : ℝ} (hr : 0 < r) (hb0 : 0 < b0) (hb1 : 0 < b1)
    (hell : ell < 2*b0) (s : OddState) (hs : s.1 ≤ 3) (N : ℕ) :
    finitePathMeasure (Sum.inr s) N (closedNoHitEvent 0 N r b0 b1 ell) ≤
      1-oddHit s (Real.log (r/b1)) (Real.log (b1/(10*b0))) := by
  let C := finitePathMeasure (Sum.inr s) N (closedNoHitEvent 0 N r b0 b1 ell)
  let I := oddHit s (Real.log (r/b1)) (Real.log (b1/(10*b0)))
  have hLimit := (odd_hit_limit s hs (Real.log (r/b1)) (Real.log (b1/(10*b0)))).const_add C
  have hTail : ∀ᶠ M : ℕ in atTop,
      C+finitePathMeasure (Sum.inr s) M (anyPairHit 0 M (Real.log (r/b1)) (Real.log (b1/(10*b0)))) ≤ 1 := by
    filter_upwards [eventually_ge_atTop N] with M hNM
    have hle := closedNoHitEvent_mass_future hr hb0 hb1 hell 0 0 N M (Nat.zero_le _) hNM
      (fun _ => (Sum.inr s,0))
    calc
      _ ≤ finitePathMeasure (Sum.inr s) M (anyPairHit 0 M (Real.log (r/b1)) (Real.log (b1/(10*b0))))ᶜ+
          finitePathMeasure (Sum.inr s) M (anyPairHit 0 M (Real.log (r/b1)) (Real.log (b1/(10*b0)))) :=
        add_le_add hle le_rfl
      _ = 1 := by
        rw [add_comm,measure_add_measure_compl (anyPairHit_measurable 0 M _ _),measure_univ]
  have hAdd : C+I ≤ 1 := le_of_tendsto hLimit hTail
  have hI : I ≠ ∞ := ne_top_of_le_ne_top (by simp : (1:ℝ≥0∞) ≠ ∞) (ordinaryMarkedHit_mass_le_one _ _ (s,0))
  exact ENNReal.le_sub_of_add_le_right hI hAdd

theorem wait_tail :
    Tendsto (fun v : ℝ => firstMarkWaitingLaw (Ici v)) atTop (𝓝 0) := by
  have he : (⋂ v : ℝ, Ici v) = ∅ := by
    ext t
    simp only [mem_iInter, mem_Ici, mem_empty_iff_false, iff_false]
    intro h
    linarith [h (t+1)]
  have hm : Antitone (fun v : ℝ => Ici v) := fun _ _ h => Ici_subset_Ici.mpr h
  have ht := tendsto_measure_iInter_atTop
    (fun _ => measurableSet_Ici.nullMeasurableSet (μ := firstMarkWaitingLaw)) hm
    (show ∃ v : ℝ, firstMarkWaitingLaw (Ici v) ≠ ∞ from ⟨0, measure_ne_top _ _⟩)
  simpa only [he, measure_empty, Function.comp_def] using ht

theorem odd_hit_failure {s : OddState} (hs : s.1 ≤ 3) (v H R : ℝ) (hH : 0 ≤ H)
    (hTail : ∀ z : RegCost, ∀ u : ℝ, 0 < u → beginningOvershoot z u H ≤ ENNReal.ofReal R) :
    1 - oddHit s v H ≤ ENNReal.ofReal R + firstMarkWaitingLaw (Ici v) := by
  have hm : Measurable (fun T : ℝ => costCurrentHit v H T univ) :=
    (costCurrentHit v H).measurable_coe MeasurableSet.univ
  have hi : oddHit s v H = ∫⁻ T, costCurrentHit v H T univ ∂firstMarkWaitingLaw := by
    rw [oddHit, ordinaryMarkedHit_first_mark_reduction v H _ hs,
        rawFirstMarkedBeginning_cost_integral (s,0) hs hm]
    simp only [zero_add]
  have hpt (T : ℝ) : (1 : ℝ≥0∞) ≤ costCurrentHit v H T univ + (ENNReal.ofReal R +
      (Ici v).indicator (fun _ => (1:ℝ≥0∞)) T) := by
    let z : RegCost := ⟨(s,T),hs⟩
    by_cases hT : T < v
    · rw [indicator_of_notMem (show T ∉ Ici v from not_le_of_gt hT), add_zero]
      have hf : markedWindowFailure v H z ≤ ENNReal.ofReal R := by
        rw [markedWindowFailure, ite_eq_left (show beginningCost z < v from hT),
          absoluteBeginningOvershoot_eq]
        exact hTail z _ (sub_pos.mpr hT)
      exact (markedWindow_partition z v H hH).symm.le.trans
        (add_le_add (markedWindowSuccess_le_cost_hit z v H) hf)
    · rw [indicator_of_mem (show T ∈ Ici v from le_of_not_gt hT)]
      exact le_add_left (le_add_left le_rfl)
  have hbound := lintegral_mono (μ := firstMarkWaitingLaw) hpt
  rw [lintegral_add_left hm, lintegral_add_left measurable_const,
    lintegral_indicator measurableSet_Ici] at hbound
  simp only [lintegral_const, measure_univ, mul_one, one_mul, Measure.restrict_apply MeasurableSet.univ,
    univ_inter] at hbound
  rw [hi, tsub_le_iff_right, add_comm]
  exact hbound

/-- 两种起点用同一个窗口。处于奇状态时从下标零检查成对事件。 -/
theorem moving_missing_visit {eps : ℝ} (heps : 0 < eps) :
    ∃ rho : ℝ, 10 < rho ∧ ∀ K : ℝ, 0 < K →
      ∀ᶠ w : ℝ in atTop, 3 ≤ w ∧ ∀ r : ℝ, w ≤ r → ∀ s : State,
        stateRatio s ≤ 23/10 → ∀ N : ℕ,
        finitePathMeasure s N
          (closedNoHitEvent (initialIndex s) N r (K*(Real.log w)^2) (rho*K*(Real.log w)^2) 1) ≤
            ENNReal.ofReal eps := by
  obtain ⟨η,C,η₀,B,hη,_,hη₀,_,he⟩ := ordinaryInitialHit_exponential (23/10)
  obtain ⟨δ,D,hδ,_,ho⟩ := beginningWindow_exponential
  have hHalf : 0 < eps/2 := by positivity
  obtain ⟨H,hH,hC,hD⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (((exponential_decay_tendsto hη C).eventually_le_const hHalf).and
      ((exponential_decay_tendsto hδ D).eventually_le_const hHalf))).exists
  obtain ⟨V,hV⟩ := eventually_atTop.mp (((exponential_decay_tendsto hη₀ B).eventually_le_const hHalf).and
    (wait_tail.eventually_le_const (ENNReal.ofReal_pos.mpr hHalf)))
  let ρ : ℝ := 10*Real.exp H
  have hρ : 10 < ρ := by dsimp [ρ]; linarith [Real.one_lt_exp_iff.mpr hH]
  have hρ' : 0 < ρ := by linarith
  have hWidth : Real.log (ρ/10) = H := by
    dsimp [ρ]
    rw [mul_div_cancel_left₀ _ (by norm_num : (10:ℝ) ≠ 0),Real.log_exp]
  refine ⟨ρ,hρ,?_⟩
  intro K hK
  filter_upwards [moving_window_cost_threshold hK hρ' V, moving_cutoff_one hK] with w hw hcut
  refine ⟨hw.1,?_⟩
  intro r hr s hs N
  have hr0 : 0 < r := by linarith [hw.1]
  have hlog : 0 < Real.log w := Real.log_pos (by linarith [hw.1])
  let b := K*(Real.log w)^2
  have hb : 0 < b := by dsimp [b]; positivity
  have hρb : 0 < ρ*b := mul_pos hρ' hb
  have heq : ρ*b = ρ*K*(Real.log w)^2 := by dsimp [b]; ring
  have hv := hV _ (hw.2 r hr)
  cases s with
  | inl s =>
    have h := canonical_closed_nohit_le_failure hr0 hb hρb hcut.2 s N
    rw [proportional_window_width hρ' hb, hWidth, heq] at h
    exact h.trans ((he s hs _ H hH.le).trans (ENNReal.ofReal_le_ofReal (by linarith [hv.1])))
  | inr s =>
    change s.1 ≤ 23/10 at hs
    have hu : s.1 ≤ 3 := by linarith
    have h := odd_closed_nohit_le_failure hr0 hb hρb hcut.2 s hu N
    rw [proportional_window_width hρ' hb, hWidth, heq] at h
    apply h.trans
    apply (odd_hit_failure hu _ H (eps/2) hH.le
      (fun z u h => (ho z u H h hH.le).1.trans (ENNReal.ofReal_le_ofReal hD))).trans
    refine (add_le_add le_rfl hv.2).trans ?_
    rw [← ENNReal.ofReal_add hHalf.le hHalf.le, add_halves]

end
end JacobsthalResearch.Visit
