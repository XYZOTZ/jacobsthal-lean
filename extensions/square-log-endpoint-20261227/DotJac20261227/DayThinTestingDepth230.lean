import DotJac20261227.DayThinTestingLeaves230

namespace DotJac20261227.DayThinTestingDepth230
open Real Filter Finset Set
open scoped Topology BigOperators
open OAI.Erdos970 ErdosPrimeInputs.HarmonicPrimeMeasure
open DotJac20261227.DayThinTestingLeaves230 DotJac20261227.DayThinRetention230
open DotJac20261227.DayThinRates230 DotJac20261227.DayThinActualRetention230
open DotJac20261227.Eq1907LongWeights DotJac20261227.Eq1908SelectedCells
noncomputable section
open Classical
set_option maxHeartbeats 1000000

/-- The true small-prime test population, including primes a little
below w, has reciprocal mass  ≤ 1.05v.  This uses the same pinned uniform
PNT input at literal exponents [.8,D]. -/
theorem actual_test_mass {δ:ℝ} (hδ:0  <  δ) (hδ1:δ  <  1) :
    ∀ᶠ w:ℝ in atTop,harmonicTotal (testP w δ)  ≤  (21/20:ℝ)*log w := by
  obtain ⟨c,C,W,hc,hC,hW,hPNT⟩:=harmonic_prime_measure
  filter_upwards [eventually_ge_atTop W,eventually_gt_atTop (1:ℝ),
    actual_x_bounds hδ,tendsto_log_atTop.eventually_ge_atTop (20*(C+1))] with w hwW hw hx hlarge
  let v:=log w
  let D:=w^δ
  have hw0:=zero_lt_one.trans hw
  have hv:0 < v:=log_pos hw
  have hD:1  ≤  D:=one_le_rpow hw.le hδ.le
  have hD0:0 < D:=zero_lt_one.trans_le hD
  have hsub:testP w δ ⊆ actualBin w (4/5) D:=by
    intro p hp
    obtain ⟨hpr,hxL,hxU⟩:=hx p hp
    have hp0:0 < (p:ℝ):=by exact_mod_cast hpr.pos
    have hplog:(4/5:ℝ)*v  <  log (p:ℝ):=by
      have hh: (9/10:ℝ)*v  ≤  log (p:ℝ):=(le_div_iff₀ hv).mp hxL
      linarith only [hh,hv]
    have hlo:w^(4/5:ℝ) < (p:ℝ):=by
      rw [rpow_def_of_pos hw0]
      exact (exp_lt_exp.mpr (by linarith only [hplog])).trans_eq (exp_log hp0)
    have hhi:(p:ℝ) ≤ w^D:=by
      have hh:log (p:ℝ) ≤ D*v:=(div_le_iff₀ hv).mp hxU
      rw [rpow_def_of_pos hw0]
      rw [←exp_log hp0]
      exact exp_le_exp.mpr (by linarith only [hh])
    unfold actualBin
    refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff' hpr.ne_zero).mpr hhi,hpr⟩,?_⟩
    change (4/5:ℝ) < x w p ∧ x w p ≤ D
    exact ⟨by linarith only [hxL],hxU⟩
  have hP := (abs_le.mp (hPNT w hwW (4/5) D (by norm_num) (by linarith) false true)).2
  have herr: exp (-c*sqrt ((4/5:ℝ)*log w))  ≤  1:=exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sqrt_nonneg _))
  have hvol:log D-log (4/5:ℝ) ≤ v+1:=by
    have hL:-1 ≤ log (4/5:ℝ):=by
      have hh:=log_le_sub_one_of_pos (by norm_num : 0 < (5/4:ℝ))
      rw [show (5/4:ℝ)=(4/5:ℝ)⁻¹ by norm_num,log_inv] at hh
      norm_num at hh
      linarith
    unfold D
    rw [log_rpow hw0]
    have hh:=mul_le_mul_of_nonneg_right hδ1.le hv.le
    linarith only [hL,hh]
  have he : C*exp (-c*sqrt ((4/5:ℝ)*log w)) ≤ C:=by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left herr hC.le
  calc
    harmonicTotal (testP w δ) ≤ ∑p∈actualBin w (4/5) D,1/(p:ℝ):=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
    _=harmonicMass w false true (4/5) D:=actualBin_mass w _ _
    _ ≤ (21/20:ℝ)*log w:=by linarith only [hP,he,hvol,hlarge]

/-- The height h=ceil(8v) contribution is O(w^-8), without invoking
Stirling: an exact finite 8-tilt suffices even with the conservative
actual prime-mass bound 1.05v. -/
theorem actual_depth_mass {δ:ℝ} (hδ:0  <  δ) (hδ1:δ  <  1) :
    ∀ᶠ w:ℝ in atTop,∀ R lam:ℝ,∀ e₀:Bool,
      (∑ I∈terminalAt w δ R lam e₀ (height w),pathWeight I) ≤ w^(-8:ℝ) := by
  filter_upwards [actual_test_mass hδ hδ1,eventually_gt_atTop (1:ℝ)] with w hH hw
  intro R lam e₀
  let F:=terminalAt w δ R lam e₀ (height w)
  let P:=testP w δ
  have hpath (I:List ℕ) (hi:I∈F):∃ (r b C:ℝ) (e:Bool),
      ActualWalk w δ R lam e₀ I r b C e  ∧  I.length=height w:=by
    obtain ⟨hn,r,b,C,e,h,_⟩:=terminalAt_iff.mp hi
    exact ⟨r,b,C,e,h,hn⟩
  have hwgt (I:List ℕ) (hi:I∈F):pathWeight I=rawWeight I.toFinset:=by
    obtain ⟨r,b,C,e,h,hn⟩:=hpath I hi
    exact (walk_finset_fields h).2.2
  have hsub (I:List ℕ) (hi:I∈F):I.toFinset ⊆ P:=by
    obtain ⟨r,b,C,e,h,hn⟩:=hpath I hi
    exact (walk_finset_fields h).1
  have hcard (I:List ℕ) (hi:I∈F):height w ≤ I.toFinset.card:=by
    obtain ⟨r,b,C,e,h,hn⟩:=hpath I hi
    rw [(walk_finset_fields h).2.1,hn]
  have hinj : Set.InjOn List.toFinset (F:Set (List ℕ)):=by
    intro I hi J hj hset
    obtain ⟨r,b,C,e,h,hn⟩:=hpath I hi
    obtain ⟨r',b',C',e',h',hn'⟩:=hpath J hj
    exact descending_inj (walk_pairwise h) (walk_pairwise h') hset
  have hsum:(∑I∈F,pathWeight I) ≤ exp (8*harmonicTotal P)/(8:ℝ)^height w:=by
    calc
      _=∑I∈F,rawWeight I.toFinset:=sum_congr rfl hwgt
      _ ≤ ∑S∈P.powerset.filter (fun S=>height w ≤ S.card),rawWeight S:=
        by
          convert selected_family_bound F List.toFinset P (fun S=>height w ≤ S.card) hsub hinj hcard using 2
          ext S; simp only [mem_filter]
      _ ≤ _:=cardinal_tail P (by norm_num) (height w)
  have hw0:=zero_lt_one.trans hw
  have hv:=log_pos hw
  have hh : 8*log w  ≤  (height w:ℝ):=Nat.le_ceil _
  have hlog8 : (207/100:ℝ) ≤ log 8:=by
    rw [show (8:ℝ)=(2:ℝ)^3 by norm_num,log_pow]
    norm_num
    linarith [log_two_gt_d9]
  have hpow : w^(82/5:ℝ) ≤ (8:ℝ)^height w:=by
    apply (log_le_log_iff (rpow_pos_of_pos hw0 _) (by positivity)).mp
    rw [log_rpow hw0,log_pow]
    nlinarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (207/100:ℝ) by norm_num),
      mul_le_mul_of_nonneg_left hlog8 (Nat.cast_nonneg (height w)),hv]
  have hExp:exp (8*harmonicTotal P) ≤ w^(42/5:ℝ):=by
    rw [rpow_def_of_pos hw0]
    exact exp_le_exp.mpr (by linarith only [hH])
  calc
    _ ≤ exp (8*harmonicTotal P)/(8:ℝ)^height w:=hsum
    _ ≤ w^(42/5:ℝ)/(8:ℝ)^height w:=div_le_div_of_nonneg_right hExp (by positivity)
    _ ≤ w^(42/5:ℝ)/w^(82/5:ℝ):=div_le_div_of_nonneg_left (rpow_pos_of_pos hw0 _).le (rpow_pos_of_pos hw0 _) hpow
    _=w^(-8:ℝ):=by rw [←rpow_sub hw0];norm_num

#print axioms actual_test_mass
#print axioms actual_depth_mass
end
end DotJac20261227.DayThinTestingDepth230
