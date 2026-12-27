import DotJac20261227.MorningMertens1890
import DotJac20261227.DayUpper170
import DotJac20261227.MorningEqualLogBins170
open Filter Real Finset Set JacobsthalQueue.FinalBridge226
open scoped Topology BigOperators
namespace DotJac20261227.MorningBetaMesh170
open MorningMertens1890 OddPrimeProduct177
noncomputable section

def betaPlus (w : ℝ) (p : ℕ) := closedInv p/log w
def betaMinus (w : ℝ) (p : ℕ) := strictInv p/log w

theorem betaPlus_source (w : ℝ) (p : ℕ) :
    betaPlus w p = 1/(E*log w*V p) := by
  simp only [betaPlus,closedInv,div_eq_mul_inv,mul_inv_rev,one_mul]; ring

theorem betaMinus_source (w : ℝ) (p : ℕ) :
    betaMinus w p = 1/(E*log w*primeBase p) := by
  simp only [betaMinus,strictInv,div_eq_mul_inv,mul_inv_rev,one_mul]; ring

/-- Uniform two-parameter Mertens accuracy on actual prime endpoints,
including the single Euler factor at the boundary. -/
theorem uniform_fixed_mesh {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ w : ℝ in atTop, ∀ p : ℕ, p.Prime → w^δ≤log (p:ℝ)/log w →
      |betaPlus w p-log (p:ℝ)/log w|≤(1/w^10)/10 ∧
      |betaMinus w p-log (p:ℝ)/log w|≤(1/w^10)/10 := by
  let a := 11/δ
  have ha : 0≤a := by dsimp [a]; positivity
  obtain ⟨X₀,hX⟩ := strict_closed_power a
  filter_upwards [eventually_ge_atTop (1000:ℝ),tendsto_log_atTop.eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hδ).eventually_ge_atTop X₀] with w hw hv hx₀
  intro p hp hb
  have hw0 : 0<w := by linarith
  have hv0 : 0<log w := by linarith
  have hwd := rpow_pos_of_pos hw0 δ
  have hpr : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hlog : w^δ≤log (p:ℝ) := by
    have h1 := (le_div_iff₀ hv0).mp hb
    nlinarith only [h1,mul_le_mul_of_nonneg_left hv hwd.le]
  have hlog0 := hwd.trans_le hlog
  have hPX : X₀≤(p:ℝ) := by linarith only [hx₀,hlog,log_le_sub_one_of_pos hpr]
  obtain ⟨hinc,hstrict⟩ := hX p hPX hp
  have ht : w^(11:ℕ)≤(log (p:ℝ))^a := by
    have h := rpow_le_rpow hwd.le hlog ha
    rw [←rpow_mul hw0.le,show δ*a=(11:ℝ) by dsimp [a]; field_simp [hδ.ne'],
      show w^(11:ℝ)=w^(11:ℕ) from rpow_natCast w 11] at h
    exact h
  have hbudget : 20*w^10≤(log (p:ℝ))^a := by
    apply le_trans _ ht
    rw [show w^11=w^10*w by ring]
    nlinarith only [mul_le_mul_of_nonneg_left (show 20≤w by linarith) (by positivity : 0≤w^10)]
  have hbound (Z : ℝ) (hz : (log (p:ℝ))^a*|Z-log (p:ℝ)|≤2) :
      |Z/log w-log (p:ℝ)/log w| ≤ (1/w^10)/10 := by
    rw [←sub_div,abs_div,abs_of_pos hv0]
    apply (div_le_iff₀ hv0).mpr
    have hsmall : |Z-log (p:ℝ)| ≤ (1/w^10)/10 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<10)).mpr
      apply (le_div_iff₀ (show 0<w^10 by positivity)).mpr
      nlinarith only [hz,mul_le_mul_of_nonneg_right hbudget (abs_nonneg (Z-log (p:ℝ)))]
    nlinarith only [hsmall,mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ)≤(1/w^10)/10)]
  exact ⟨hbound _ (by linarith only [hinc]),hbound _ hstrict⟩

/-- Literal prime-cell tests. The retained odd step gets the stronger
closed-endpoint two-parent bound; the omitted odd step has zero child. -/
theorem uniform_source_cell {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ w : ℝ in atTop, ∀ (p : ℕ) (l R : ℝ), p.Prime → w^δ≤l →
      log w*l≤log (p:ℝ) → log (p:ℝ)≤log w*l+1/w^20 →
      let Γ := 1/w^10
      let y := l-Γ
      y≤ betaMinus w p ∧
      (R<3*l-Γ/2 → R≤3*betaMinus w p) ∧
      (3*l-Γ/2≤R → 2*betaPlus w p≤R-y) := by
  filter_upwards [uniform_fixed_mesh hδ,eventually_ge_atTop (1000:ℝ),
    tendsto_log_atTop.eventually_ge_atTop (1:ℝ)] with w hm hw hv
  intro p l R hp hl hL hU
  dsimp only
  have hw0 : 0<w := by linarith
  have hv0 : 0<log w := by linarith
  have h1 : 1≤w := by linarith
  have h10 : 10≤w^10 := (show 10≤w by linarith).trans (le_self_pow₀ h1 (by norm_num))
  have hw10 : 0<w^10 := by positivity
  have hden : 10*w^10≤w^20 := by
    calc
      _ ≤ w^10*w^10 := mul_le_mul_of_nonneg_right h10 hw10.le
      _ = _ := by ring
  have hξ : 1/w^20≤(1/w^10)/10 := by
    calc
      _ ≤ 1/(10*w^10) := one_div_le_one_div_of_le (by positivity) hden
      _ = _ := by field_simp [hw0.ne']
  have hG : 0≤(1/w^10)/10 := by positivity
  have hscale : l≤log (p:ℝ)/log w := (le_div_iff₀ hv0).mpr (by linarith only [hL,mul_comm l (log w)])
  have htop : log (p:ℝ)/log w≤l+(1/w^10)/10 := by
    apply (div_le_iff₀ hv0).mpr
    nlinarith only [hU,hξ,mul_le_mul_of_nonneg_left hv hG]
  obtain ⟨hplus,hminus⟩ := hm p hp (hl.trans hscale)
  have hA := (abs_le.mp hplus).2
  have hB := (abs_le.mp hminus).1
  refine ⟨by linarith,?_,?_⟩
  · intro hr; linarith
  · intro hr; linarith

/-- No manual lower x≥D or width test is needed when the cutoff prime
actually belongs to a numbered bin from the original construction. -/
theorem uniform_indexed_cell {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∀ᶠ w : ℝ in atTop, ∀ (i p : ℕ) (R : ℝ),
      i<MorningEqualLogBins170.count w δ → p.Prime →
      MorningEqualLogBins170.edge w δ i<(p:ℝ) → (p:ℝ)≤MorningEqualLogBins170.edge w δ (i+1) →
      let l := log (MorningEqualLogBins170.edge w δ i)/log w
      let Γ := 1/w^10
      let y := l-Γ
      y≤ betaMinus w p ∧ (R<3*l-Γ/2 → R≤3*betaMinus w p) ∧
      (3*l-Γ/2≤R → 2*betaPlus w p≤R-y) := by
  filter_upwards [uniform_source_cell hδ,MorningEqualLogBins170.eventual_grid hδ',
    tendsto_log_atTop.eventually_gt_atTop (0:ℝ),eventually_gt_atTop (0:ℝ)] with w hs hg hv hw
  intro i p R hi hp hL hU
  let l := log (MorningEqualLogBins170.edge w δ i)/log w
  have hvL : log w*l=log (MorningEqualLogBins170.edge w δ i) := by
    dsimp only [l]; field_simp [hv.ne']
  obtain ⟨hx,_,hwidthL,hwidthU⟩ := hg.2 i hi
  have hstep : 0≤ MorningEqualLogBins170.step w δ := by
    have hdif : log (MorningEqualLogBins170.edge w δ (i+1))-log (MorningEqualLogBins170.edge w δ i)
        = MorningEqualLogBins170.step w δ := by
      simp only [MorningEqualLogBins170.edge, log_exp,Nat.cast_add,Nat.cast_one]; ring
    rw [hdif] at hwidthL
    exact (show 0≤1/(2*w^20) by positivity).trans hwidthL
  have hltag : w^δ≤l := by
    apply (le_div_iff₀ hv).mpr
    simp only [MorningEqualLogBins170.edge,log_exp,MorningEqualLogBins170.lo]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hstep)
  have hpl : log w*l≤log (p:ℝ) := by rw [hvL]; exact log_le_log hx hL.le
  have hpr : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hpu : log (p:ℝ)≤log w*l+1/w^20 := by
    rw [hvL]; linarith only [log_le_log hpr hU,hwidthU]
  exact hs p l R hp hltag hpl hpu

theorem sourceV_pos (z : ℝ) : 0<V z := by
  unfold V
  apply prod_pos
  intro p hp
  simpa only [base,one_div] using (base_bounds (Nat.mem_primesLE.mp hp).2.two_le).1

theorem sourceV_antitone : Antitone V := by
  intro x z hx
  unfold V
  apply subset_product_lower
  · intro p hp
    obtain ⟨hl,hpr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hl.trans (Nat.floor_mono hx),hpr⟩
  · intro p hp
    have hb := base_bounds (Nat.mem_primesLE.mp hp).2.two_le
    simpa only [base,one_div] using And.intro hb.1.le hb.2

theorem root_first_cell {Y : ℝ→ℕ} (hY : Growth Y) (lam : ℝ) :
    ∀ᶠ z : ℝ in atTop, ∀ p : ℕ, (p:ℝ)≤z →
      betaPlus (log z) p < log (Y z : ℝ)/log (log z)+lam*log (log z) := by
  filter_upwards [(DayUpper170.root_tends_two hY lam).eventually (lt_mem_nhds (show (1:ℝ)<2 by norm_num)),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_gt_atTop (0:ℝ)] with z hr hv
  intro p hp
  have hEV : 0<E*log (log z) := mul_pos E_pos hv
  have hz : 0<1/(E*log (log z)*V z) := one_div_pos.mpr (mul_pos hEV (sourceV_pos z))
  have hR := (lt_div_iff₀ hz).mp (show 1 < DayRoot170.rootRatio lam Y z from hr)
  rw [betaPlus_source]
  have hlow := one_div_le_one_div_of_le (mul_pos hEV (sourceV_pos z))
    (mul_le_mul_of_nonneg_left (sourceV_antitone hp) hEV.le)
  exact hlow.trans_lt (by simpa only [one_mul] using hR)

#print axioms uniform_indexed_cell
#print axioms sourceV_pos
#print axioms sourceV_antitone
#print axioms root_first_cell
#print axioms betaPlus_source
#print axioms betaMinus_source
#print axioms uniform_fixed_mesh
#print axioms uniform_source_cell
end
end DotJac20261227.MorningBetaMesh170