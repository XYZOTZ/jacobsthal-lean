import DotJac20261227.DayInnerStrong1912
import DotJac20261227.MorningBetaMesh170
import DotJac20261227.DayUpper170
import DotJac20261227.DayInnerShift1912
import DotJac20261227.DayInnerRelative170
import DotJac20261227.CloudEulerWeight170

open Real Finset Set Filter Topology
open scoped BigOperators Topology
open JacobsthalQueue.Cell JacobsthalQueue.FinalBridge226
namespace DotJac20261227.DayThetaStrong1912
open DotJac20261227.DayActualMesh170 DotJac20261227.DayOuterModel170
open DotJac20261227.DayScheduledOuter170 DotJac20261227.DayInnerSchedule170
open DotJac20261227.DayPathFamilies170 DotJac20261227.DayFirstStop170
open DotJac20261227.DayOuterTelescope DotJac20261227.DayOuter1893
open DotJac20261227.DayInnerStrong1912 DotJac20261227.MorningBetaMesh170
noncomputable section
open Classical

def sideTheta (θ : ℝ) (e : Bool) : ℝ := if e then 1+θ else θ

def ThetaStrong (θ E v R₀ Γ : ℝ) (l : ℕ→ℝ) (low all s Q : Finset ℕ) (e : Bool) : Prop :=
  Prefix all Q ∧ Q⊆ all ∧ Disjoint s Q ∧
    sideTheta θ e*beta E v (low∪Q)≤ param R₀ Γ l s Q e

theorem theta_child (θ E v R₀ Γ : ℝ) (l : ℕ→ℝ) (low all : Finset ℕ)
    (hθ0 : 0≤ θ) (hθ1 : θ≤1) (hE : 0< E) (hv : 0< v)
    (primes : ∀ p∈ low∪all,p.Prime)
    (cells : Cells E v Γ l low all) {s Q : Finset ℕ} {e : Bool} {p : ℕ}
    (hI : ThetaStrong θ E v R₀ Γ l low all s Q e)
    (hp : p∈ nextRows (keep R₀ Γ l) s Q e) :
    ThetaStrong θ E v R₀ Γ l low all (insert p s) (prBelow Q p) (!e) := by
  obtain ⟨hpre,hq,hdis,hr⟩ := hI
  have hpQ : p∈ Q := next_sub (keep R₀ Γ l) (fun _ _ => filter_subset ..) s Q e hp
  have pm : ∀ q∈ low∪Q,q.Prime := fun q h => primes q (by
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ h
    · exact mem_union_right _ (hq h))
  have hcell := cells Q hpre p hpQ
  obtain ⟨hq',hdis'⟩ := general_child hq hdis hpQ
  refine ⟨prefix_child hpre hpQ,hq',hdis',?_⟩
  have hcap : coord E v low Q p≤ beta E v (low∪Q) := by
    apply beta_mono hE hv _ pm
    intro q h
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_filter.mp h).1
  have hplus : coord E v low Q p≤ coord E v low Q (p+1) := by
    apply beta_mono hE hv
    · intro q h
      rcases mem_union.mp h with h|h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp h).1,Nat.lt_succ_of_lt (mem_filter.mp h).2⟩)
    · intro q h
      apply pm q
      rcases mem_union.mp h with h|h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_filter.mp h).1
  have hp0 := coord_pos hE hv pm p
  have hnew := param_update R₀ Γ l
    (show p∉ s from fun hh => disjoint_left.mp hdis hh hpQ) Q (prBelow Q p) e (!e)
  cases e
  · have hrkeep : 3*l p-Γ/2≤ param R₀ Γ l s Q false := by
      have hh : p∈ keep R₀ Γ l s Q := by simpa only [nextRows,Bool.false_eq_true,ite_false] using hp
      exact (mem_filter.mp hh).2
    have hstrong := hcell.2.2 (param R₀ Γ l s Q false) hrkeep
    change (1+θ)*coord E v low Q p≤ param R₀ Γ l (insert p s) (prBelow Q p) true
    change param R₀ Γ l (insert p s) (prBelow Q p) true=
      param R₀ Γ l s Q false-(l p-Γ) at hnew
    rw [hnew]
    have hθ := mul_le_mul_of_nonneg_right (show 1+θ≤2 by linarith) hp0.le
    nlinarith only [hstrong,mul_le_mul_of_nonneg_left hplus (show 0≤(2:ℝ) by norm_num),hθ]
  · change (1+θ)*beta E v (low∪Q)≤ param R₀ Γ l s Q true at hr
    change θ*coord E v low Q p≤ param R₀ Γ l (insert p s) (prBelow Q p) false
    change param R₀ Γ l (insert p s) (prBelow Q p) false=
      param R₀ Γ l s Q true-(l p-Γ) at hnew
    rw [hnew]
    nlinarith only [hcap,hcell.1,hr,mul_le_mul_of_nonneg_left hcap hθ0]

/-- The stronger root slack parameter is preserved by any real first-stop
tree, at both stopped and retained visited states. -/
theorem theta_visit (θ E v R₀ Γ : ℝ) (l : ℕ→ℝ) (low all : Finset ℕ)
    (hθ0 : 0≤ θ) (hθ1 : θ≤1) (hE : 0< E) (hv : 0< v)
    (primes : ∀ p∈ low∪all,p.Prime)
    (cells : Cells E v Γ l low all) (stop : Stop) (term : Bool) (n : ℕ)
    (s Q : Finset ℕ) (e : Bool)
    (hI : ThetaStrong θ E v R₀ Γ l low all s Q e) {a : State}
    (ha : a∈ visit stop (keep R₀ Γ l) term n s Q e) :
    ThetaStrong θ E v R₀ Γ l low all a.1 a.2.1 a.2.2 := by
  induction n generalizing s Q e a with
  | zero =>
    simp only [visit,rootSet] at ha
    split at ha
    · simp only [Finset.mem_singleton] at ha
      subst a
      exact hI
    · simp at ha
  | succ n ih =>
    simp only [visit] at ha
    split at ha
    · simp only [rootSet] at ha
      split at ha
      · simp only [Finset.mem_singleton] at ha
        subst a
        exact hI
      · simp at ha
    · rcases mem_union.mp ha with ha|ha
      · simp only [rootSet] at ha
        split at ha
        · simp only [Finset.mem_singleton] at ha
          subst a
          exact hI
        · simp at ha
      · rcases mem_biUnion.mp ha with ⟨p,hp,hp'⟩
        have hc := theta_child θ E v R₀ Γ l low all hθ0 hθ1 hE hv primes cells hI hp
        exact ih _ _ _ hc hp'

theorem theta_visited_radius_lower (θ E v R₀ Γ : ℝ) (l : ℕ→ℝ) (low all : Finset ℕ)
    (hθ0 : 0≤ θ) (hθ1 : θ≤1) (hE : 0< E) (hv : 0< v)
    (primes : ∀ p∈ low∪all,p.Prime)
    (cells : Cells E v Γ l low all) (stop : Stop) (term : Bool) (n : ℕ)
    (s Q : Finset ℕ) (e : Bool) (hI : ThetaStrong θ E v R₀ Γ l low all s Q e)
    {a : State} (ha : a∈ visit stop (keep R₀ Γ l) term n s Q e) :
    sideTheta θ a.2.2*beta E v low≤ param R₀ Γ l a.1 a.2.1 a.2.2 := by
  obtain ⟨_,hq,_,hr⟩ := theta_visit θ E v R₀ Γ l low all hθ0 hθ1 hE hv primes cells stop term n s Q e hI ha
  have pm : ∀ p∈ low∪a.2.1,p.Prime := fun p h=> primes p (by
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ h
    · exact mem_union_right _ (hq h))
  have mono : beta E v low≤ beta E v (low∪a.2.1) := beta_mono hE hv subset_union_left pm
  have hcoef : 0≤ sideTheta θ a.2.2 := by
    cases a.2.2 <;> simp [sideTheta] <;> linarith
  exact (mul_le_mul_of_nonneg_left mono hcoef).trans hr

/-- Outer threshold 0.999 leaves enough slack after subtracting the
entire g plus real tracking displacement. -/
theorem shift_root_threshold (e : Bool) {b R R' : ℝ}
    (h : sideTheta (999/1000:ℝ) e*b≤ R)
    (hs : |R-R'|≤(9/1000:ℝ)*b) :
    sideMin e*b≤ R' := by
  cases e <;> simp only [sideTheta,sideMin,Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;>
    linarith only [h,(abs_le.mp hs).2]

theorem eventual_shift_budget {δ : ℝ} (hδ : 0< δ) (C : ℝ) (hC : 0≤ C) :
    ∀ᶠ w : ℝ in atTop,C*log w≤(9/1000:ℝ)*(w^δ/2) := by
  let ε : ℝ := (9/2000)/(C+1)
  have he : 0< ε := by dsimp [ε]; positivity
  have hh := (isLittleO_log_rpow_atTop hδ).bound he
  filter_upwards [hh,eventually_ge_atTop (2:ℝ)] with w hp hw
  have hw0 : 0< w := by linarith
  have hv : 0< log w := log_pos (by linarith)
  have hd := rpow_pos_of_pos hw0 δ
  have hlog : log w≤ ε*w^δ := by
    simpa only [norm_eq_abs,abs_of_pos hv,abs_of_pos hd] using hp
  have heC : C*ε≤(9/2000:ℝ) := by
    dsimp [ε]
    have hpos : 0< C+1 := by linarith
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hpos).mpr
    nlinarith only [hC]
  calc
    _≤ C*(ε*w^δ) := mul_le_mul_of_nonneg_left hlog hC
    _=(C*ε)*w^δ := by ring
    _≤(9/2000:ℝ)*w^δ := mul_le_mul_of_nonneg_right heC hd.le
    _=_ := by ring


/-- The genuine outer sieve root has ratio tending to two, so the
stronger θ=0.999 invariant can be started on both parities. -/
theorem actual_outer_start_theta {Y : ℝ→ℕ} (hY : Growth Y) (lam : ℝ) :
    ∀ᶠ z : ℝ in atTop, ∀ e : Bool,
      sideTheta (999/1000:ℝ) e*(1/(E*log (log z)*V z))≤
        log (Y z:ℝ)/log (log z)+lam*log (log z) := by
  filter_upwards [(DayUpper170.root_tends_two hY lam).eventually
    (lt_mem_nhds (show (1999/1000:ℝ)<2 by norm_num)),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_gt_atTop (0:ℝ)] with z hr hv
  intro e
  have hb : 0<1/(E*log (log z)*V z) :=
    one_div_pos.mpr (mul_pos (mul_pos E_pos hv) (sourceV_pos z))
  have hroot := (lt_div_iff₀ hb).mp (show (1999/1000:ℝ)< DayRoot170.rootRatio lam Y z from hr)
  cases e
  · simp only [sideTheta,Bool.false_eq_true,ite_false]
    linarith only [hroot,hb]
  · simp only [sideTheta,ite_true]
    linarith only [hroot]

/-- Outer tracked displacement C·v is absorbed by the 0.009 spare
ratio at its actual cutoff U=w^D. -/
theorem actual_outer_to_inner_start {δ : ℝ} (hδ : 0< δ) (C : ℝ) (hC : 0≤ C) :
    ∀ᶠ w : ℝ in atTop, ∀ (R R' : ℝ) (e : Bool),
      let b := beta E (log w) (Nat.primesLE ⌊w^(w^δ)⌋₊)
      sideTheta (999/1000:ℝ) e*b≤ R →
      |R-R'|≤ C*log w → sideMin e*b≤ R' := by
  filter_upwards [eventual_shift_budget hδ C hC,
    DayInnerShift1912.actual_beta_U_lower hδ] with w hbudget hb
  intro R R' e
  dsimp only
  intro h htrack
  have hb' : w^δ/2≤ beta E (log w) (Nat.primesLE ⌊w^(w^δ)⌋₊) := hb
  exact shift_root_threshold e h
    (htrack.trans (hbudget.trans (mul_le_mul_of_nonneg_left hb' (by norm_num))))

/-- The real second-tree Euler weight needs only a crude power bound
for its high-radius exponential loss, not another asymptotic theorem. -/
theorem actual_inner_outer_product_le_wsq {δ : ℝ} (hδ : 0< δ) (hδ1 : δ<1) :
    ∀ᶠ w : ℝ in atTop,
      let u := w^((log w)^4)
      let U := w^(w^δ)
      ⌊u⌋₊≤⌊U⌋₊ →
      (∏ p∈ DayCutoffs170.outer ⌊u⌋₊ ⌊U⌋₊,(1+1/(p:ℝ)))≤ w^2 := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (MorningMertens1890.inclusive_log_power 0)
  have hsmall := (isLittleO_log_rpow_atTop (show 0<(1:ℝ) by norm_num)).bound
    (show 0<1/(2*E) from one_div_pos.mpr (mul_pos (by norm_num) E_pos))
  filter_upwards [eventually_ge_atTop (max T 2),
    tendsto_log_atTop.eventually_ge_atTop (1:ℝ),hsmall] with w hw hv hlogsmall
  dsimp only
  intro hcut
  let u := w^((log w)^4)
  let U := w^(w^δ)
  have hw0 : 0< w := by linarith [le_max_right T (2:ℝ)]
  have hw1 : 1≤ w := by linarith [le_max_right T (2:ℝ)]
  have hv0 : 0< log w := by linarith
  have hD : 1≤ w^δ := one_le_rpow hw1 hδ.le
  have hDle : w^δ≤ w := (rpow_le_rpow_of_exponent_le hw1 hδ1.le).trans_eq (rpow_one w)
  have hU : w≤ U := by
    dsimp only [U]
    conv_lhs => rw [←rpow_one w]
    exact rpow_le_rpow_of_exponent_le hw1 hD
  have hI := hT U ((le_max_left T (2:ℝ)).trans (hw.trans hU))
  change (log U)^(0:ℝ)*|MorningMertens1890.closedInv U-log U|≤1 at hI
  rw [rpow_zero,one_mul] at hI
  have hlogU : log U=w^δ*log w := by dsimp only [U]; rw [log_rpow hw0]
  rw [hlogU] at hI
  have hDv : 1≤ w^δ*log w := one_le_mul_of_one_le_of_one_le hD hv
  have hInv : MorningMertens1890.closedInv U≤2*(w^δ*log w) := by
    linarith only [(abs_le.mp hI).2,hDv]
  have hlog : log w≤ w/(2*E) := by
    have hh : log w≤(1/(2*E))*w := by
      simpa only [norm_eq_abs,abs_of_pos hv0,abs_of_pos hw0,rpow_one] using hlogsmall
    convert hh using 1
    ring
  have hEv : 2*E*log w≤ w := by
    nlinarith only [(le_div_iff₀ (show 0<2*E from mul_pos (by norm_num) E_pos)).mp hlog]
  have hUv : V u≤1 := by
    have hp : ∀ p∈ Nat.primesLE ⌊u⌋₊,0≤1-1/(p:ℝ) ∧ 1-1/(p:ℝ)≤1 := by
      intro p hp
      have h := OddPrimeProduct177.base_bounds (Nat.mem_primesLE.mp hp).2.two_le
      simpa only [OddPrimeProduct177.base,one_div] using And.intro h.1.le h.2
    have h := OddPrimeProduct177.subset_product_lower (∅:Finset ℕ)
      (Nat.primesLE ⌊u⌋₊) (empty_subset _) (fun p=>1-1/(p:ℝ)) hp
    simpa [V] using h
  have hInvEq : 1/V U=E*MorningMertens1890.closedInv U := by
    unfold MorningMertens1890.closedInv
    field_simp [E_pos.ne', (sourceV_pos U).ne']
  change (∏ p∈ CloudEulerWeight170.actualOuter u U,(1+1/(p:ℝ)))≤ w^2
  calc
    _≤ V u/V U := by simpa only [one_div] using CloudEulerWeight170.actual_outer_product_le_ratio u U hcut
    _≤1/V U := div_le_div_of_nonneg_right hUv (sourceV_pos U).le
    _=E*MorningMertens1890.closedInv U := hInvEq
    _≤ E*(2*(w^δ*log w)) := mul_le_mul_of_nonneg_left hInv E_pos.le
    _=w^δ*(2*E*log w) := by ring
    _≤ w*w := mul_le_mul hDle hEv (mul_nonneg (mul_nonneg (by norm_num) E_pos.le) hv0.le) hw0.le
    _=w^2 := by ring

#print axioms actual_outer_start_theta
#print axioms actual_outer_to_inner_start
#print axioms actual_inner_outer_product_le_wsq

#print axioms theta_child
#print axioms theta_visit
#print axioms theta_visited_radius_lower
#print axioms shift_root_threshold
#print axioms eventual_shift_budget
end
end DotJac20261227.DayThetaStrong1912
