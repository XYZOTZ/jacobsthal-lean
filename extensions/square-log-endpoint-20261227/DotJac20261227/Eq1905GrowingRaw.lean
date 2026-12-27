import DotJac20261227.Eq1905Growing

/-! The actual raw path kernel has the claimed endpoint law after every
deterministic number of steps. Thus the compact-to-uniform reduction
applies to every interval of every raw path, not just an abstract process. -/
namespace DotJac20261227.Eq1905GrowingRaw
open Filter Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal
open OAI.Erdos970 NumberTheoryLean.FinitePathMeasures Erdos970Dependency.MarkedVisits
open DotJac20261227.Eq1905Growing
noncomputable section

theorem raw_endpoint_power (a n : ℕ) (past : RawHistory a) :
    (rawExtension a (a+n) past).map (rawLast (a+n)) =
      (costKernel^n) (rawLast a past) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero,pow_zero,rawExtension,Kernel.partialTraj_self]
    change (Measure.dirac past).map (rawLast a) = Measure.dirac (rawLast a past)
    exact Measure.map_dirac' (rawLast_measurable a) past
  | succ n ih =>
    ext B hB
    rw [Measure.map_apply (rawLast_measurable _) hB]
    have hraw : rawExtension a (a+(n+1)) =
        rawExtension (a+n) (a+(n+1)) ∘ₖ rawExtension a (a+n) :=
      (Kernel.partialTraj_comp_partialTraj (X:=fun _=>CostState) (κ:=historyKernel)
        (show a≤a+n by omega) (show a+n≤a+(n+1) by omega)).symm
    rw [hraw,Kernel.comp_apply' _ _ _ ((rawLast_measurable _) hB)]
    have step (h : RawHistory (a+n)) :
        rawExtension (a+n) (a+(n+1)) h (rawLast (a+(n+1)) ⁻¹' B) =
          costKernel (rawLast (a+n) h) B := by
      rw [←Measure.map_apply (rawLast_measurable _) hB]
      exact congrArg (fun q : Measure CostState => q B) (rawExtension_last_step _ _)
    simp_rw [step]
    have hp : costKernel^(n+1) = costKernel ∘ₖ (costKernel^n) := pow_succ' _ _
    rw [hp,Kernel.comp_apply' _ _ _ hB,←ih,
      lintegral_map (f:=fun z => costKernel z B) (costKernel.measurable_coe hB)
        (rawLast_measurable _)]

def badWindow {N : ℕ} (a b : Finset.Iic N) (μ slack : ℝ) : Set (RawHistory N) :=
  {h | a.1≤b.1 ∧ (h a).2 + μ * ((b.1-a.1:ℕ):ℝ) + slack < (h b).2}

lemma badWindow_measurable {N : ℕ} (a b : Finset.Iic N) (μ slack : ℝ) :
    MeasurableSet (badWindow a b μ slack) :=
  by
    apply (MeasurableSet.const _).inter
    exact measurableSet_lt (f:=fun h : RawHistory N => (h a).2 + μ * ((b.1-a.1:ℕ):ℝ) + slack)
      (g:=fun h : RawHistory N => (h b).2)
      (((measurable_snd.comp (measurable_pi_apply a)).add measurable_const).add measurable_const)
      (measurable_snd.comp (measurable_pi_apply b))

theorem continuation_window_probability (a b : ℕ) (hab : a≤b) (past : RawHistory a)
    (μ slack : ℝ) :
    rawExtension a b past (badWindow (⟨a,Finset.mem_Iic.mpr hab⟩ : Finset.Iic b) ⟨b,by simp⟩ μ slack) =
      (costKernel^(b-a)) (rawLast a past) (upperDeviation (rawLast a past) μ slack (b-a)) := by
  let E := upperDeviation (rawLast a past) μ slack (b-a)
  have he : (rawExtension a b past).map (rawLast b) = (costKernel^(b-a)) (rawLast a past) := by
    have hg := raw_endpoint_power a (b-a) past
    rw [show a+(b-a)=b by omega] at hg
    exact hg
  rw [←he,Measure.map_apply (rawLast_measurable _) (upperDeviation_measurable ..)]
  apply measure_congr
  filter_upwards [rawExtension_retains_prefix hab past] with y hy
  have hval := congrFun hy (⟨a,by simp⟩ : Finset.Iic a)
  change y ⟨a,_⟩ = rawLast a past at hval
  apply propext
  change (a≤b ∧ (y ⟨a,_⟩).2 + μ * ((b-a:ℕ):ℝ) + slack < (rawLast b y).2) ↔
    (rawLast a past).2 + μ * ((b-a:ℕ):ℝ) + slack < (rawLast b y).2
  simp [hval,hab]

/-- A genuine interval [a,b] in the actual N-step raw trajectory. The
root can be arbitrary; neither its ratio nor the left endpoint is bounded. -/
theorem actual_window_bound {N : ℕ} (a b : Finset.Iic N) (past : RawHistory 0)
    (μ slack : ℝ) (B : ℝ≥0∞) (hμ : 0<μ) (hslack : 0 ≤ slack)
    (hcompact : ∀ n ≤ N, ∀ z : CostState, stateRatio z.1 ≤ 1+μ⁻¹ →
      (costKernel ^ n) z (upperDeviation z μ slack n) ≤ B) :
    rawExtension 0 N past (badWindow a b μ slack) ≤ B := by
  by_cases hab : a.1 ≤ b.1
  · let ab : Finset.Iic b.1 := ⟨a.1,Finset.mem_Iic.mpr hab⟩
    let bb : Finset.Iic b.1 := ⟨b.1,by simp⟩
    have hbN := Finset.mem_Iic.mp b.2
    have hp : (rawExtension 0 N past).map (rawPrefix hbN)=rawExtension 0 b.1 past :=
      Kernel.partialTraj_map_frestrictLe₂_apply (X:=fun _=>CostState) (κ:=historyKernel) past hbN
    have eq : badWindow a b μ slack = rawPrefix hbN ⁻¹' badWindow ab bb μ slack := rfl
    rw [eq,←Measure.map_apply (rawPrefix_measurable hbN) (badWindow_measurable ..),hp]
    have hc : rawExtension 0 b.1= rawExtension a.1 b.1 ∘ₖ rawExtension 0 a.1 :=
      (Kernel.partialTraj_comp_partialTraj (X:=fun _=>CostState) (κ:=historyKernel)
        (Nat.zero_le _) hab).symm
    rw [hc,Kernel.comp_apply' _ _ _ (badWindow_measurable ..)]
    calc
      _ ≤ ∫⁻ _y,B ∂rawExtension 0 a.1 past := by
        apply lintegral_mono
        intro y
        change rawExtension a.1 b.1 y (badWindow ab bb μ slack) ≤ B
        rw [show rawExtension a.1 b.1 y (badWindow ab bb μ slack) = _ from
          continuation_window_probability _ _ hab y μ slack]
        exact uniform_from_compact μ slack N B hμ hslack hcompact _ (by omega) _
      _ = B := by simp
  · have he : badWindow a b μ slack=∅ := by
      ext h; simp [badWindow,hab]
    simp [he]

theorem actual_all_windows {N : ℕ} (past : RawHistory 0)
    (μ slack : ℝ) (B : ℝ≥0∞) (hμ : 0<μ) (hslack : 0 ≤ slack)
    (hcompact : ∀ n ≤ N, ∀ z : CostState, stateRatio z.1 ≤ 1+μ⁻¹ →
      (costKernel ^ n) z (upperDeviation z μ slack n) ≤ B) :
    rawExtension 0 N past (⋃ a : Finset.Iic N, ⋃ b : Finset.Iic N, badWindow a b μ slack) ≤
      ((N+1:ℕ):ℝ≥0∞)^2 * B := by
  classical
  calc
    _ ≤ ∑' a : Finset.Iic N, rawExtension 0 N past (⋃ b : Finset.Iic N, badWindow a b μ slack) :=
      measure_iUnion_le _
    _ ≤ ∑' _a : Finset.Iic N, ∑' _b : Finset.Iic N, B := by
      apply ENNReal.tsum_le_tsum
      intro a
      exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum
        (fun b => actual_window_bound a b past μ slack B hμ hslack hcompact))
    _ = _ := by simp [tsum_fintype,Finset.sum_const,nsmul_eq_mul,pow_two,mul_assoc]

end
end DotJac20261227.Eq1905GrowingRaw
