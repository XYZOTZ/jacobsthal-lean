import DotJac20261227.DayThinBetaWalkFields230
import DotJac20261227.Eq1916AllFields
import DotJac20261227.DayEarlySplit230

open Real Filter Finset Set MeasureTheory ProbabilityTheory JacobsthalQueue.FinalBridge226
open scoped BigOperators ENNReal ProbabilityTheory Topology
namespace DotJac20261227.DayThinBetaRectangle230
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open FiniteHistoryTransport FinitePathMeasures FinitePathGeometry TransitionKernels
open HarmonicWeightKernel ArrivalKernelGeometry RegeneratingInverseBands
open DotJac20261227.DayThinBetaWalkFields230 DotJac20261227.DayThinBetaIntervals230
open DotJac20261227.DayThinRetention230 DotJac20261227.DayThinActualRetention230
open DotJac20261227.DayThinRates230 DotJac20261227.MorningBetaMesh170
open DotJac20261227.Eq1916WordRows DotJac20261227.Eq1916PathCells
noncomputable section
open Classical

def lower (w:ℝ) (I:List ℕ) (j:ℕ) := betaMinus w (pick I j)
def upper (w:ℝ) (I:List ℕ) (j:ℕ) := betaPlus w (pick I j)
def shift (w:ℝ) := w^(-(1/2:ℝ))
def width (w:ℝ) := 4*(log w)^12/w

def betaCylinder (w gauge:ℝ) (I:List ℕ) : Set (Hist CostState I.length) :=
  word (cells gauge (lower w I) (upper w I)) I.length

theorem betaPlus_cap {w δ:ℝ} (hv:0<log w) {p:ℕ} (hp:p∈testP w δ) :
    betaPlus w p  ≤  cutoffBeta w δ := by
  obtain ⟨hple,hpr⟩:=Nat.mem_primesLE.mp (mem_filter.mp hp).1
  have hreal : (p:ℝ)  ≤  w^(w^δ):=(Nat.le_floor_iff' hpr.ne_zero).mp hple
  rw [betaPlus_source,cutoffBeta]
  apply one_div_le_one_div_of_le
    (mul_pos (mul_pos E_pos hv) (sourceV_pos _))
  exact mul_le_mul_of_nonneg_left (sourceV_antitone hreal) (mul_nonneg E_pos.le hv.le)

/-- Actual width budget from the uniform beta intervals. A single
source shift pays the entire path width and the strict odd admission. -/
theorem uniform_shift_budget :
    ∀ᶠ w:ℝ in atTop,0<shift w  ∧  0  ≤  width w  ∧  shift w  ≤  1  ∧  ((height w:ℝ)+3)*width w  ≤  shift w  ∧  2*(height w:ℝ)*width w  ≤  shift w := by
  have h := (isLittleO_pow_exp_pos_mul_atTop 13 (show 0<(1/2:ℝ) by norm_num)).bound
    (show 0<(1/100:ℝ) by norm_num)
  filter_upwards [tendsto_log_atTop.eventually h,
    eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop (10:ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (1:ℝ)] with w hp hw hv hl
  let v:=log w
  have hv0:0<v:=by change 10  ≤  v at hv;linarith
  have hw0:0<w:=zero_lt_one.trans hw
  have h1:100*v^13  ≤  exp (v/2):=by
    simp only [Real.norm_eq_abs,abs_of_pos (exp_pos _)] at hp
    change |v^13| ≤ 1/100*exp ((1/2:ℝ)*v) at hp
    rw [abs_of_nonneg (pow_nonneg hv0.le _),show (1/2:ℝ)*v=v/2 by ring] at hp
    linarith only [hp]
  have hσ:shift w=exp (v/2)/w:=by
    unfold shift
    rw [rpow_def_of_pos hw0,←exp_log hw0,←exp_sub]
    congr 1
    simp only [log_exp]
    ring
  have hN: (height w:ℝ)  ≤  9*v:=(A_bounds hv hl).2.2
  have hη : 0  ≤  width w:=by unfold width;positivity
  refine ⟨rpow_pos_of_pos hw0 _,hη,rpow_le_one_of_one_le_of_nonpos hw.le (by norm_num),?_,?_⟩
  · rw [hσ]
    calc
      _  ≤  (12*v)*width w:=mul_le_mul_of_nonneg_right (by linarith) hη
      _=48*v^13/w:=by unfold width;dsimp [v];ring
      _  ≤  _:=div_le_div_of_nonneg_right (by linarith only [h1,pow_nonneg hv0.le 13]) hw0.le
  · rw [hσ]
    calc
      _  ≤  2*(9*v)*width w:=by gcongr
      _=72*v^13/w:=by unfold width;dsimp [v];ring
      _  ≤  _:=div_le_div_of_nonneg_right (by linarith only [h1,pow_nonneg hv0.le 13]) hw0.le

/-- Exact positive ordered reciprocal-volume rectangle for every genuine
nonempty source path. The resource bounds on the root (1917) are not
used to assume the interior admission: it follows from Walk. -/
theorem actual_rectangle {δ:ℝ} (hδ:0<δ) :
    ∀ᶠ w:ℝ in atTop,∀ (R lam:ℝ) (e₀:Bool) (I:List ℕ) (r b C:ℝ) (e:Bool),
      ActualWalk w δ R lam e₀ I r b C e → I≠[] →
      ∀ (s:State),bit s=e₀→
      currentExponent (log (R+shift w)) (s,0)=cutoffBeta w δ→
      0<R+shift w→
      pathKernel harmonicKernel I.length (fun _=>(s,0)) (betaCylinder w (log (R+shift w)) I) =
        ∏j∈range I.length,ENNReal.ofReal (log (upper w I j)-log (lower w I j))  ∧  ∏j∈range I.length,ENNReal.ofReal (1/(pick I j:ℝ))  ≤  pathKernel harmonicKernel I.length (fun _=>(s,0)) (betaCylinder w (log (R+shift w)) I) := by
  filter_upwards [actual_beta_width hδ,uniform_shift_budget,actual_x_bounds hδ,
    tendsto_log_atTop.eventually_gt_atTop (0:ℝ)] with w hη hs hxb hv
  intro R lam e₀ I r b C e path hne s hside hcut hr
  obtain ⟨hmem,hord,_,_,_,_⟩:=walk_index_fields path
  have hlen : I.length  ≤  height w:=by
    induction path with
    | root => simp
    | @step I r b C e p path hn ht hp hord hkeep _ => simp;omega
  have hwidth (p:ℕ) (hp:p∈testP w δ) :
      0  ≤  betaPlus w p-betaMinus w p  ∧  betaPlus w p-betaMinus w p  ≤  width w := by
    have hpr: p.Prime:=(hxb p hp).1
    refine ⟨?_,hη p hp⟩
    rw [beta_interval_gap hv hpr]
    exact div_nonneg (beta_minus_pos hv p).le (by exact sub_nonneg.mpr (show (1:ℝ)  ≤  p by exact_mod_cast hpr.one_lt.le))
  have hshift : ((I.length:ℝ)+3)*width w  ≤  shift w :=
    (mul_le_mul_of_nonneg_right (by gcongr) hs.2.1).trans hs.2.2.2.1
  let g0:=log (R+shift w)
  have hroot : gapValue g0 (s,0)=R+shift w:=by
    change exp (log (R+shift w)-0)=_
    rw [sub_zero,exp_log hr]
  have hmass:
      pathKernel harmonicKernel I.length (fun _=>(s,0)) (betaCylinder w g0 I)=
        ∏j∈range I.length,ENNReal.ofReal (log (upper w I j)-log (lower w I j)) := by
    unfold betaCylinder
    apply harmonic_word_mass
    · intro j hj
      exact ⟨beta_minus_pos hv _,sub_nonneg.mp (hwidth _ (hmem j hj)).1⟩
    · change upper w I 0  ≤  currentExponent g0 (s,0)
      rw [hcut]
      exact betaPlus_cap hv (hmem 0 (by cases I <;> simp_all))
    · intro j hj
      exact beta_interval_order hv (hord j (j+1) (by omega) hj)
    · intro j hj hb
      change bitAt (bit s) j=false at hb
      rw [hside] at hb
      change 3*upper w I j  ≤  gapValue g0 (s,0)-∑i∈range j,upper w I i
      rw [hroot]
      exact odd_rectangle path hs.2.1 hwidth hshift j hj hb
  refine ⟨hmass,?_⟩
  rw [hmass]
  apply Finset.prod_le_prod
  intro j hj
  have hpr: (pick I j).Prime:=(hxb _ (hmem j (mem_range.mp hj))).1
  have hvol:1/(pick I j:ℝ)  ≤  log (upper w I j)-log (lower w I j):=by
    have hh:0<(pick I j:ℝ):=by exact_mod_cast hpr.pos
    have hp:0<(pick I j:ℝ)-1:=sub_pos.mpr (by exact_mod_cast hpr.one_lt)
    unfold upper lower
    rw [←log_div (beta_plus_pos hv _).ne' (beta_minus_pos hv _).ne']
    have he:betaPlus w (pick I j)/betaMinus w (pick I j)=
        (pick I j:ℝ)/((pick I j:ℝ)-1):=by
      rw [beta_interval_identity w hpr]
      field_simp [(beta_plus_pos hv _).ne',hh.ne',hp.ne']
    rw [he]
    exact (reciprocal_interval hv hpr).2
  exact ENNReal.ofReal_le_ofReal hvol

#print axioms betaPlus_cap
#print axioms uniform_shift_budget
#print axioms actual_rectangle
end
end DotJac20261227.DayThinBetaRectangle230
