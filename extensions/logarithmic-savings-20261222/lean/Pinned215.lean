import ReadyGain
import PinnedDecay
open Real Set MeasureTheory Filter Topology
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open BuchstabBridge LinearSieveFunctions Erdos970Dependency.StandardBoundary NormalizedDeficits Dickman
namespace JacobsthalQueue.Fixed
open Flow
noncomputable section
def sieveRef : Bool→ℝ→ℝ := fun i => if i then F sieveA else f sieveA

theorem sieveRef_reg : (∀ i,ContinuousOn (sieveRef i) (Ioi 0)) ∧
    (∀ i,Measurable (sieveRef i)) ∧ RefODE (sieveRef false) (sieveRef true) := by
  have hF : ∀ x : ℝ,x≠0 → ContinuousAt (F sieveA) x := fun x hx => F_continuousAt _ hx
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i;cases i
    · exact (f_continuous _).continuousOn
    · exact fun x hx => (hF x (show x≠0 from (show 0<x from hx).ne')).continuousWithinAt
  · intro i;cases i
    · exact (f_continuous _).measurable
    · apply measurable_of_continuousOn_compl_singleton 0
      exact fun x hx => (hF x (by simpa using hx)).continuousWithinAt
  · intro s hs; exact mass_f_hasDerivAt _ hs
  · intro s hs; exact mass_F_hasDerivAt _ (by linarith)
  · intro s hs hs'
    apply (hasDerivAt_const s sieveA).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (zero_lt_one.trans hs) hs'] with y hy
    change y*F sieveA y=sieveA
    rw [F_initial _ hy.1 hy.2.le];field_simp [hy.1.ne']

theorem sieveRef_decay (i : Bool) (x : ℝ) (hx : 1≤x) :
    |sieveRef i x-1|≤sieveA*exp 3*exp (-x) := by
  have hd : gap x ≤ sieveA*exp 3*exp (-x) := by
    calc
      _ ≤ sieveA*Dickman.rho (x-1) := by
        rw [gap_eq_rho hx]
        exact div_le_self (mul_nonneg sieveA_pos.le (rho_nonneg _)) hx
      _ ≤ sieveA*(exp 2*exp (-(x-1))) :=
        mul_le_mul_of_nonneg_left (rho_exp_bound (by linarith)) sieveA_pos.le
      _ = _ := by rw [mul_assoc,←exp_add,←exp_add]; ring_nf
  cases i
  · change |f sieveA x-1|≤_
    rw [abs_sub_comm,show 1-f sieveA x=lowerDeficit x by rfl,abs_of_pos (deficits_pos hx).1]
    apply le_trans _ hd
    rw [←deficit_sum]; exact le_add_of_nonneg_right (deficits_pos hx).2.le
  · change |F sieveA x-1|≤_
    rw [show F sieveA x-1=upperDeficit x by rfl,abs_of_pos (deficits_pos hx).2]
    apply le_trans _ hd
    rw [←deficit_sum]; exact le_add_of_nonneg_left (deficits_pos hx).1.le

/-- §158 (1755), with no separate differentiation, integration or boundary
coefficient hypothesis. This is a continuous area gain, not a discrete sieve bound. -/
theorem full_pinned_gain {Q : Pair} {D K b : ℝ} (hb : 2≤b) (hstrip : b≤D)
    (hK : 0≤K) (hf : PairCont Q)
    (fixed : ∀ i r x, x∈Icc 1 D → Q i r x=step Q i r x)
    (bounded : ∀ i r x, x∈Icc 1 D → |Q i r x|≤K) :
    8/3+4*log (b/2)-(2+3*log 3)*(1/2-1/b) ≤ Area Q (f sieveA) (F sieveA) b ∧
    4*log (b/2)<Area Q (f sieveA) (F sieveA) b := by
  have hD : 1≤D := by linarith
  have reg := sieveRef_reg
  have pos := mul_pos sieveA_pos (exp_pos 3)
  apply continuous_gain_comparison hb hstrip hK hf fixed bounded (pinned_initial_area hD fixed)
  · exact area_cont (ref:=sieveRef) hD hK hf fixed bounded reg.1 pos sieveRef_decay
  · intro x hx
    exact moving_area_hasDerivAt (ref:=sieveRef) hx hK hf reg.2.2 fixed bounded reg.1 reg.2.1 pos sieveRef_decay

theorem exists_pinned_gain {D : ℝ} (hD : 1≤D) :
    ∃ Q : Pair, PairCont Q ∧
      (∀ i r x, x∈Icc 1 D → Q i r x=step Q i r x) ∧
      ∀ b∈Icc 2 D, 8/3+4*log (b/2)-(2+3*log 3)*(1/2-1/b) ≤ Area Q (f sieveA) (F sieveA) b ∧
        4*log (b/2)<Area Q (f sieveA) (F sieveA) b := by
  obtain ⟨Q,hq,⟨K,hK,hbound⟩,hfix,_⟩ := exists_flow hD
  exact ⟨Q,hq,hfix,fun b hb => full_pinned_gain hb.1 hb.2 hK hq hfix hbound⟩
end
end JacobsthalQueue.Fixed
