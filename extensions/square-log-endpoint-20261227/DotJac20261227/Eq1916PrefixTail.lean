import DotJac20261227.Eq1916HarmonicHistory
namespace DotJac20261227.Eq1916PrefixTail
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open OAI.Erdos970.NumberTheoryLean
open FiniteHistoryTransport
noncomputable section

def histPrefix {X:Type*} {a b:ℕ} (h:a ≤ b) (x:Hist X b):Hist X a :=
  fun k=>x ⟨k.val,Finset.mem_Iic.mpr ((Finset.mem_Iic.mp k.property).trans h)⟩

lemma prefix_measurable {X:Type*} [MeasurableSpace X] {a b:ℕ} (h:a ≤ b) :
    Measurable (histPrefix (X:=X) h) := by
  exact Measurable.of_eval (fun _=>measurable_pi_apply _)

lemma prefix_refl {X:Type*} {a:ℕ} (x:Hist X a) :
    histPrefix le_rfl x=x := by funext k; rfl

lemma prefix_extend {X:Type*} [MeasurableSpace X] {a b:ℕ} (h:a ≤ b) (x:Hist X b) (y:X) :
    histPrefix (h.trans b.le_succ) (extend b x y)=histPrefix h x := by
  funext k
  exact extend_previous b x y ⟨k.val,Finset.mem_Iic.mpr ((Finset.mem_Iic.mp k.property).trans h)⟩

/-- True histPrefix event under the s-finite harmonic kernel admits exact
unrestricted continuation, retaining every histPrefix coordinate. -/
theorem prefix_endpoint_integral {X:Type*} [MeasurableSpace X] (K:Kernel X X)
    [IsSFiniteKernel K] (a m:ℕ) (root:Hist X 0) (A:Set (Hist X a))
    (hA:MeasurableSet A) {F:X → ℝ≥0∞} (hF:Measurable F) :
    ∫⁻ h in (histPrefix (Nat.le_add_right a m)) ⁻¹' A,
       F (last (a+m) h) ∂pathKernel K (a+m) root =
    ∫⁻ h in A, (∫⁻ y,F y ∂(K^m) (last a h)) ∂pathKernel K a root := by
  induction m generalizing F with
  | zero =>
    simp only [Nat.add_zero,pow_zero]
    have hpre:(histPrefix (le_rfl:a ≤ a))⁻¹' A=A:=by
      ext h
      change histPrefix (le_rfl:a ≤ a) h ∈ A ↔ h ∈ A
      rw [prefix_refl]
    rw [hpre]
    apply lintegral_congr
    intro h
    change F (last a h)=∫⁻ y,F y ∂Measure.dirac (last a h)
    exact (lintegral_dirac' _ hF).symm
  | succ m ih =>
    let B:Set (Hist X (a+m+1)):= (histPrefix (Nat.le_add_right a (m+1)))⁻¹' A
    have hB:MeasurableSet B:=hA.preimage (prefix_measurable _)
    change (∫⁻ h in B,F (last (a+m+1) h) ∂pathKernel K (a+m+1) root)=_
    rw [←lintegral_indicator hB]
    have hM:Measurable (B.indicator (fun h=>F (last (a+m+1) h))) :=
      (hF.comp (last_measurable _)).indicator hB
    rw [lintegral_pathKernel_succ K _ root hM]
    let G:X → ℝ≥0∞:=fun x=>∫⁻ y,F y ∂K x
    have hG:Measurable G:=hF.lintegral_kernel
    have he:(fun h:Hist X (a+m)=>∫⁻ y,B.indicator (fun H=>F (last (a+m+1) H)) (extend (a+m) h y) ∂K (last (a+m) h)) =
      ((histPrefix (Nat.le_add_right a m))⁻¹' A).indicator (fun h=>G (last (a+m) h)) := by
      funext h
      by_cases hh:histPrefix (Nat.le_add_right a m) h ∈ A
      · rw [indicator_of_mem (show h ∈ (histPrefix (Nat.le_add_right a m))⁻¹' A from hh)]
        apply lintegral_congr
        intro y
        rw [indicator_of_mem (show extend (a+m) h y ∈ B by
          change histPrefix (Nat.le_add_right a (m+1)) (extend (a+m) h y) ∈ A
          rw [prefix_extend (Nat.le_add_right a m)]; exact hh),extend_last]
      · rw [indicator_of_notMem (show h ∉ (histPrefix (Nat.le_add_right a m))⁻¹' A from hh)]
        have hz:(fun y=>B.indicator (fun H=>F (last (a+m+1) H)) (extend (a+m) h y))=fun _=>0 := by
          funext y
          rw [indicator_of_notMem (show extend (a+m) h y ∉ B by
            change histPrefix (Nat.le_add_right a (m+1)) (extend (a+m) h y) ∉ A
            rw [prefix_extend (Nat.le_add_right a m)]; exact hh)]
        rw [hz,lintegral_zero]
    rw [he,lintegral_indicator (hA.preimage (prefix_measurable _)),ih hG]
    have hp:K^(m+1)=K ∘ₖ (K^m):=by
      simpa only [Nat.add_comm,pow_one] using Kernel.pow_add K 1 m
    apply lintegral_congr
    intro h
    rw [hp,Kernel.lintegral_comp _ _ _ hF]

def joint {X:Type*} {a m:ℕ} (A:Set (Hist X a)) (C:Set X) : Set (Hist X (a+m)) :=
  ((histPrefix (Nat.le_add_right a m))⁻¹' A) ∩ (last (a+m))⁻¹' C

lemma joint_measurable {X:Type*} [MeasurableSpace X] {a m:ℕ} {A:Set (Hist X a)} {C:Set X}
    (hA:MeasurableSet A) (hC:MeasurableSet C) : MeasurableSet (joint (m:=m) A C) :=
  (hA.preimage (prefix_measurable _)).inter (hC.preimage (last_measurable _))

theorem exact_joint_mass {X:Type*} [MeasurableSpace X] (K:Kernel X X)
    [IsSFiniteKernel K] (a m:ℕ) (root:Hist X 0) (A:Set (Hist X a))
    (C:Set X) (hA:MeasurableSet A) (hC:MeasurableSet C) :
    pathKernel K (a+m) root (joint (m:=m) A C)=
    ∫⁻ h in A, (K^m) (last a h) C ∂pathKernel K a root := by
  let F:X → ℝ≥0∞:=C.indicator (fun _=>1)
  have hF:Measurable F:=measurable_const.indicator hC
  rw [←lintegral_indicator_one (joint_measurable (m:=m) hA hC)]
  have hI:(joint (m:=m) A C).indicator (1:Hist X (a+m) → ℝ≥0∞)=
    ((histPrefix (Nat.le_add_right a m))⁻¹' A).indicator (fun h=>F (last (a+m) h)) := by
    funext h
    by_cases ha:histPrefix (Nat.le_add_right a m) h ∈ A <;>
      by_cases hc:last (a+m) h ∈ C <;> simp [joint,F,ha,hc]
  rw [hI,lintegral_indicator (hA.preimage (prefix_measurable _)),prefix_endpoint_integral K a m root A hA hF]
  apply lintegral_congr
  intro h
  change (∫⁻ y,C.indicator (1:X → ℝ≥0∞) y ∂(K^m) (last a h))=_
  exact lintegral_indicator_one hC

end
end DotJac20261227.Eq1916PrefixTail








