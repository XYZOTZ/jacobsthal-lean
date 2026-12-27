import DotJac20261227.Eq1908PrimeCells

namespace DotJac20261227.Eq1908OriginalGrid
open Filter Finset Set
open scoped Topology BigOperators
open OAI.Erdos970
open ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
open Eq1908PrimeCells
noncomputable section

/-- Equal subdivision in log(p) used in (1889); no dyadic approximation. -/
def segments (w D : ℝ) : ℕ := ⌈(w-D*Real.log w)/w^(-20:ℝ)⌉₊
def step (w D : ℝ) : ℝ := (w-D*Real.log w)/(segments w D:ℝ)
def lower (w D : ℝ) (i : ℕ) : ℝ := D+(i:ℝ)*(step w D / Real.log w)
def upper (w D : ℝ) (i : ℕ) : ℝ := lower w D (i+1)

theorem gap_eventually {δ:ℝ} (hδ:δ<1) :
    ∀ᶠ w:ℝ in atTop, w^(-20:ℝ) ≤ w-w^δ*Real.log w := by
  have hd:0<1-δ:=by linarith
  have ht := (isLittleO_log_rpow_atTop hd).bound (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [ht,eventually_ge_atTop (2:ℝ)] with w hh hw
  have hw':1<w:=by linarith
  have hw0:=zero_lt_one.trans hw'
  have ht' : Real.log w ≤ 1/2*w^(1-δ) := by
    simpa only [Real.norm_eq_abs,abs_of_pos (Real.log_pos hw'),abs_of_pos (Real.rpow_pos_of_pos hw0 _)] using hh
  have h := mul_le_mul_of_nonneg_left ht' (Real.rpow_nonneg hw0.le δ)
  have hm : w^δ * (1/2*w^(1-δ)) = w/2 := by
    calc
      _ = 1/2*(w^δ*w^(1-δ)) := by ring
      _ = w/2 := by rw [←Real.rpow_add hw0, show δ+(1-δ)=1 by ring,Real.rpow_one]; ring
  rw [hm] at h
  have hn : w^(-20:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hw'.le (by norm_num)
  linarith

theorem step_bounds {w D:ℝ} (hw:1<w) (hg:w^(-20:ℝ) ≤ w-D*Real.log w) :
    0<(segments w D:ℝ) ∧ w^(-20:ℝ)/2 ≤ step w D ∧ step w D ≤ w^(-20:ℝ) := by
  let z := w^(-20:ℝ)
  let t := w-D*Real.log w
  have hz:0<z:=Real.rpow_pos_of_pos (zero_lt_one.trans hw) _
  have hzt:z ≤ t:=hg
  have hq:1 ≤ t/z := (one_le_div hz).mpr hzt
  have hl : t/z ≤ (segments w D:ℝ) := Nat.le_ceil _
  have hu : (segments w D:ℝ)<t/z+1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ t/z)
  have hpos : 0<(segments w D:ℝ) := by linarith
  have hbound : (segments w D:ℝ) ≤ 2*(t/z) := by linarith
  have hb := mul_le_mul_of_nonneg_right hbound hz.le
  have htid : 2*(t/z)*z=2*t := by field_simp
  rw [htid] at hb
  have hc := (div_le_iff₀ hz).mp hl
  refine ⟨hpos,?_,?_⟩
  · change z/2 ≤ t/(segments w D:ℝ)
    apply (le_div_iff₀ hpos).mpr
    nlinarith only [hb]
  · change t/(segments w D:ℝ) ≤ z
    exact (div_le_iff₀ hpos).mpr (by linarith [mul_comm z (segments w D:ℝ)])

theorem cells_fit {w D:ℝ} (hw:1<w) (hg:w^(-20:ℝ) ≤ w-D*Real.log w)
    (i:Fin (segments w D)) :
    D ≤ lower w D i ∧ lower w D i ≤ upper w D i ∧
    w^(-20:ℝ)/2 ≤ (upper w D i-lower w D i)*Real.log w ∧
    (upper w D i-lower w D i)*Real.log w ≤ w^(-20:ℝ) ∧ upper w D i*Real.log w ≤ w := by
  obtain ⟨hN,hsl,hsu⟩:=step_bounds hw hg
  have hv:=Real.log_pos hw
  have hs:0 ≤ step w D:=le_trans (by positivity) hsl
  have hq:0 ≤ step w D/Real.log w:=div_nonneg hs hv.le
  have hh:(upper w D i-lower w D i)*Real.log w=step w D:=by
    unfold upper lower
    push_cast
    field_simp
    ring
  have hin:(i:ℝ)+1 ≤ (segments w D:ℝ):=by exact_mod_cast (Nat.succ_le_of_lt i.isLt)
  have hiz := mul_le_mul_of_nonneg_right hin hs
  have hfull : (segments w D:ℝ)*step w D=w-D*Real.log w:=by unfold step; field_simp
  rw [hfull] at hiz
  have ha0 : D ≤ lower w D i := by unfold lower; have := mul_nonneg (Nat.cast_nonneg (i:ℕ)) hq; linarith
  have hle : lower w D i ≤ upper w D i := by unfold upper lower; push_cast; nlinarith only [hq]
  refine ⟨ha0,hle,by rwa [hh],by rwa [hh],?_⟩
  unfold upper lower
  push_cast
  calc
    _ = D*Real.log w+((i:ℝ)+1)*step w D := by field_simp
    _ ≤ w := by linarith

theorem separated {w D:ℝ} (hw:1<w) (hg:w^(-20:ℝ) ≤ w-D*Real.log w)
    {i j : Fin (segments w D)} (hij:i<j) : upper w D i ≤ lower w D j := by
  have hstep:= (step_bounds hw hg).2.1
  have hq:0 ≤ step w D/Real.log w := div_nonneg (le_trans (by positivity) hstep) (Real.log_pos hw).le
  unfold upper lower
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt hij) : (↑(i.val+1):ℝ) ≤ j.val) hq)

/-- (1908) for every index of the actual original ceiling grid, including
its two end cells, with both uniform relative error and a uniform upper
bound on the true reciprocal-prime mass. -/
theorem actual_grid_mass {δ A:ℝ} (hδ:0<δ) (hδ1:δ<1) (hA:0 ≤ A) :
    ∀ᶠ w:ℝ in atTop, ∀ i:Fin (segments w (w^δ)),
      let a:=lower w (w^δ) i
      let b:=upper w (w^δ) i
      |harmonicMass w false true a b-(Real.log b-Real.log a)| ≤ w^(-A)*(Real.log b-Real.log a) ∧
      harmonicMass w false true a b ≤ (1+w^(-A))*w^(-20:ℝ)/((w^δ)*Real.log w) := by
  filter_upwards [actual_cell_relative hδ hA,gap_eventually hδ1,eventually_ge_atTop (2:ℝ)] with w hc hg hw2
  intro i
  dsimp only
  have hw:1<w:=by linarith
  have hv:=Real.log_pos hw
  have hD:=Real.rpow_pos_of_pos (zero_lt_one.trans hw) δ
  let a:=lower w (w^δ) i
  let b:=upper w (w^δ) i
  obtain ⟨ha,hab,hmin,hmax,hend⟩ := cells_fit hw hg i
  have he := hc _ _ ha hab hmin hend
  refine ⟨he,?_⟩
  have ha0:0<a:=hD.trans_le ha
  have hb0:0<b:=ha0.trans_le hab
  have hd:=Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  rw [Real.log_div hb0.ne' ha0.ne'] at hd
  have hvol : Real.log b-Real.log a ≤ (b-a)/w^δ := by
    calc
      _ ≤ b/a-1 := hd
      _ = (b-a)/a := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hD ha
  have hz:0 ≤ 1+w^(-A) := by positivity
  calc
    _ ≤ (1+w^(-A))*(Real.log b-Real.log a) := by linarith [(abs_le.mp he).2]
    _ ≤ (1+w^(-A))*((b-a)/w^δ) := mul_le_mul_of_nonneg_left hvol hz
    _ ≤ _ := by
      apply (le_div_iff₀ (mul_pos hD hv)).mpr
      calc
        _ = (1+w^(-A))*((b-a)*Real.log w) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hmax hz
end
end DotJac20261227.Eq1908OriginalGrid



