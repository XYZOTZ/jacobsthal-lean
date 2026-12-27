import DotJac20261227.Eq1916FiniteWindow
namespace DotJac20261227.Eq1916OddWindow
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory ENNReal
open OAI.Erdos970
open NumberTheoryLean.TransitionKernels NumberTheoryLean.FinitePathMeasures
open NumberTheoryLean.PairedCostProcess NumberTheoryLean.CostReturnLaw
open NumberTheoryLean.InitialRegeneration NumberTheoryLean.KernelPotential
open NumberTheoryLean.PairedCostGrouping
open Erdos970Dependency.MarkedVisits
open AbsorptionCutoff.Renewal
noncomputable section

/-- For an actual odd regeneration state at cost zero, the time-to-first-mark
is the pinned law firstMarkWaitingLaw (no preceding artificial even draw).
The following exponential estimate includes that waiting-time tail. -/
theorem odd_return_hit_exponential :
    ∃ η C η₀ B : ℝ, 0<η ∧ 0<C ∧ 0<η₀ ∧ 0 ≤ B ∧
      ∀ s : OddState, s.1 ≤ 3 → ∀ v H : ℝ, 0 ≤ H → 1-ordinaryMarkedHit v H (s,0) univ ≤ ENNReal.ofReal (C*Real.exp (-η*H)+B*Real.exp (-η₀*v)) := by
  classical
  obtain ⟨η,C,hη,hC,hTail⟩ := beginningWindow_exponential
  obtain ⟨η₀,hη₀,hM,_⟩ := marked_waiting_common_exponential_moment
  let B := (costTransform firstMarkWaitingLaw η₀).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hMB : costTransform firstMarkWaitingLaw η₀ = ENNReal.ofReal B := (ENNReal.ofReal_toReal hM.ne).symm
  refine ⟨η,C,η₀,B,hη,hC,hη₀,hB,?_⟩
  intro s hs v H hH
  let F : ℝ → ℝ≥0∞ := fun x => costCurrentHit v H x univ
  have hF : Measurable F := (costCurrentHit v H).measurable_coe MeasurableSet.univ
  let R := ENNReal.ofReal (C*Real.exp (-η*H))
  have hreturn : ((s,0) : OddCost) ∈ returnSet := hs
  have hid : ordinaryMarkedHit v H (s,0) univ = ∫⁻ x,F x ∂firstMarkWaitingLaw := by
    rw [ordinaryMarkedHit_first_mark_reduction v H (s,0) hreturn,
      rawFirstMarkedBeginning_cost_integral (s,0) hreturn hF]
    simp
  have hp (x : ℝ) : 1 ≤ F x+R+(Ici v).indicator (fun _ => (1:ℝ≥0∞)) x := by
    by_cases hx : x<v
    · let z : RegCost := ⟨(s,x),hs⟩
      have he : beginningCost z=x := rfl
      have hfail : markedWindowFailure v H z ≤ R := by
        rw [markedWindowFailure,ite_eq_left (show beginningCost z < v by simpa only [he] using hx),
          absoluteBeginningOvershoot_eq]
        exact (hTail z _ H (by rw [he]; linarith) hH).1
      rw [indicator_of_notMem (show x ∉ Ici v from not_le.mpr hx),add_zero]
      calc
        1 = markedWindowSuccess v H z+markedWindowFailure v H z := (markedWindow_partition z v H hH).symm
        _ ≤ _ := add_le_add (markedWindowSuccess_le_cost_hit z v H) hfail
    · rw [indicator_of_mem (show x ∈ Ici v from le_of_not_gt hx)]
      exact le_add_left le_rfl
  have htot : 1 ≤ (∫⁻ x,F x ∂firstMarkWaitingLaw)+R+firstMarkWaitingLaw (Ici v) := by
    calc
      1 = ∫⁻ _x,(1:ℝ≥0∞) ∂firstMarkWaitingLaw := by simp
      _ ≤ _ := lintegral_mono hp
      _ = _ := by rw [lintegral_add_left (show Measurable (fun a : ℝ => F a + R) from hF.add measurable_const),lintegral_add_left hF,
                       lintegral_indicator measurableSet_Ici]; simp
  have ht := cost_tail_le_transform firstMarkWaitingLaw hη₀.le v
  rw [hMB,←ENNReal.ofReal_mul (Real.exp_pos _).le] at ht
  rw [hid]
  apply tsub_le_iff_right.mpr
  have hadd := htot.trans (add_le_add le_rfl ht)
  dsimp only [R] at hadd
  rw [add_assoc,←ENNReal.ofReal_add (mul_nonneg hC.le (Real.exp_pos _).le)
    (mul_nonneg (Real.exp_pos _).le hB),mul_comm (Real.exp (-η₀*v)) B] at hadd
  simpa only [add_comm] using hadd

/-- Finite histories from an odd regeneration root start their pair checks at
index zero. The arbitrary-N closed-no-hit event is controlled by the full
first-hit failure, without assuming a minimum number of cycles. -/
theorem odd_closed_le_failure {r b₀ b₁ ell : ℝ} (hr : 0<r) (hb₀ : 0<b₀) (hb₁ : 0<b₁)
    (hell : ell<2*b₀) (s : OddState) (hs : s.1 ≤ 3) (N : ℕ) :
    finitePathMeasure (Sum.inr s) N (closedNoHitEvent 0 N r b₀ b₁ ell) ≤ 1-ordinaryMarkedHit (Real.log (r/b₁)) (Real.log (b₁/(10*b₀))) (s,0) univ := by
  classical
  let v := Real.log (r/b₁)
  let H := Real.log (b₁/(10*b₀))
  let past : RawHistory 0 := fun _ => (Sum.inr s,0)
  let z : OddCost := (s,0)
  let C := finitePathMeasure (Sum.inr s) N (closedNoHitEvent 0 N r b₀ b₁ ell)
  have he : rawLast 0 past=embedOdd z := rfl
  have hret : z ∈ returnSet := hs
  have hm : canonicalPairVisitKernel 0 v H past univ=ordinaryMarkedHit v H z univ := by
    rw [canonicalPairVisit_mass,he,consecutiveMarkedHit_after_regeneration,
      hitOrReturn,Kernel.piecewise_apply,ite_eq_left hret,Kernel.id_apply,lintegral_dirac']
    exact (ordinaryMarkedHit v H).measurable_coe MeasurableSet.univ
  have hlim := finite_history_length_exhausts (canonicalPairVisitKernel 0 v H past)
  simp_rw [canonicalPairVisit_bounded_mass,hm] at hlim
  have hfuture : ∀ᶠ m:ℕ in atTop,
      C+rawExtension 0 m past (anyPairHit 0 m v H) ≤ 1 := by
    filter_upwards [eventually_ge_atTop N] with m hm'
    have hle := closedNoHitEvent_mass_future hr hb₀ hb₁ hell 0 0 N m (Nat.zero_le _) hm' past
    calc
      _ ≤ rawExtension 0 m past (anyPairHit 0 m v H)ᶜ+rawExtension 0 m past (anyPairHit 0 m v H) :=
        add_le_add hle le_rfl
      _ = 1 := by rw [add_comm,measure_add_measure_compl (anyPairHit_measurable 0 m v H),measure_univ]
  have hc := le_of_tendsto (hlim.const_add C) hfuture
  exact ENNReal.le_sub_of_add_le_right
    (ne_top_of_le_ne_top (by simp : (1:ℝ≥0∞) ≠ ∞) (ordinaryMarkedHit_mass_le_one v H z)) hc

/-- The same power-saving closed-window bound also holds when the actual
outer path begins at its odd root (which lies in the regeneration range). -/
theorem odd_closed_power (a b c:ℝ) (hab:a<b) (hbc:b<c) :
    ∃κ M:ℝ,0<κ ∧ 0<M ∧ ∀w:ℝ,1 ≤ w → Real.log 10 ≤ (b-a)*Real.log w → ∀r:ℝ,w^c ≤ r → ∀s:OddState,s.1 ≤ 3 → ∀(N:ℕ) (ell:ℝ),ell<2*w^a → finitePathMeasure (Sum.inr s) N (closedNoHitEvent 0 N r (w^a) (w^b) ell) ≤ ENNReal.ofReal (M*w^(-κ)) := by
  obtain ⟨η,C,η₀,B,hη,hC,hη₀,hB,hu⟩ := odd_return_hit_exponential
  let κ := min (η*(b-a)) (η₀*(c-b))
  have hk : 0<κ := lt_min (mul_pos hη (sub_pos.mpr hab)) (mul_pos hη₀ (sub_pos.mpr hbc))
  refine ⟨κ,C*Real.exp (η*Real.log 10)+B,hk,by positivity,?_⟩
  intro w hw hwidth r hr s hs N ell hEll
  have hw0 : 0 < w := lt_of_lt_of_le zero_lt_one hw
  have hL : 0 ≤ Real.log w := Real.log_nonneg hw
  have hr0 : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos hw0 _) hr
  have hlogr := Real.log_le_log (Real.rpow_pos_of_pos hw0 _) hr
  rw [Real.log_rpow hw0] at hlogr
  have h1 : Real.log (r/w^b)=Real.log r-b*Real.log w := by
    rw [Real.log_div hr0.ne' (Real.rpow_pos_of_pos hw0 _).ne', Real.log_rpow hw0]
  have h2 : Real.log (w^b/(10*w^a)) = (b-a)*Real.log w-Real.log 10 := by
    rw [Real.log_div (Real.rpow_pos_of_pos hw0 _).ne' (by positivity),
      Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hw0 _).ne',
      Real.log_rpow hw0, Real.log_rpow hw0]
    ring
  have hH : 0 ≤ Real.log (w^b/(10*w^a)) := by rw [h2]; linarith
  refine (odd_closed_le_failure hr0 (Real.rpow_pos_of_pos hw0 a) (Real.rpow_pos_of_pos hw0 b) hEll s hs N).trans ((hu s hs _ _ hH).trans (ENNReal.ofReal_le_ofReal ?_))
  have hA := mul_le_mul_of_nonneg_right (min_le_left (η*(b-a)) (η₀*(c-b))) hL
  have hB' := mul_le_mul_of_nonneg_right (min_le_right (η*(b-a)) (η₀*(c-b))) hL
  change κ*Real.log w ≤ _ at hA hB'
  have u : Real.exp (-η*Real.log (w^b/(10*w^a))) ≤ Real.exp (η*Real.log 10)*w^(-κ) := by
    rw [h2, Real.rpow_def_of_pos hw0, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [hA]
  have v : Real.exp (-η₀*Real.log (r/w^b)) ≤ w^(-κ) := by
    rw [h1, Real.rpow_def_of_pos hw0]
    apply Real.exp_le_exp.mpr
    nlinarith only [hB', mul_le_mul_of_nonneg_left hlogr hη₀.le]
  nlinarith only [mul_le_mul_of_nonneg_left u hC.le,mul_le_mul_of_nonneg_left v hB]


end
end DotJac20261227.Eq1916OddWindow



