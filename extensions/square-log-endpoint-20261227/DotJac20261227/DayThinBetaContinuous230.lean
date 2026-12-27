import DotJac20261227.DayThinBetaRectangle230

open Real Filter Finset
open scoped BigOperators Topology
namespace DotJac20261227.DayThinBetaContinuous230
open DotJac20261227.DayThinBetaRectangle230 DotJac20261227.DayThinBetaWalkFields230
open DotJac20261227.DayThinBetaIntervals230 DotJac20261227.DayThinRates230
open DotJac20261227.DayThinActualRetention230 DotJac20261227.DayThinRetention230
open DotJac20261227.MorningBetaMesh170 DotJac20261227.Eq1916WordRows
noncomputable section
open Classical

def rad (r₀:ℝ) (u:ℕ→ℝ) (j:ℕ) := r₀-∑ i∈range j,u i

theorem rad_succ (r₀:ℝ) (u:ℕ→ℝ) (j:ℕ) : rad r₀ u (j+1)=rad r₀ u j-u j := by
  unfold rad
  rw [Finset.sum_range_succ]
  ring

/-- All actual legal continuous prefixes remain in the paper's stronger
domains [2,∞) and [1,∞), despite the slightly enlarged pinned state
spaces. This is an induction on the actual odd admission and ordering. -/
theorem continuous_domain (n:ℕ) (u:ℕ→ℝ) (r₀ B:ℝ) (e₀:Bool)
    (_hB:0 < B) (_hu:∀j  <  n,0 < u j)
    (hfirst:u 0  ≤  B)
    (horder:∀j,j+1  <  n→u (j+1)  ≤  u j)
    (hroot:if e₀ then 2*B  ≤  r₀ else B  ≤  r₀)
    (hodd:∀j  <  n,bitAt e₀ j=false→3*u j  ≤  rad r₀ u j) :
    ∀j  <  n,if bitAt e₀ (j+1) then 2*u j  ≤  rad r₀ u (j+1)
      else u j  ≤  rad r₀ u (j+1) := by
  intro j
  induction j with
  | zero =>
      intro hj
      rw [bitAt,rad_succ]
      have hr:rad r₀ u 0=r₀:=by simp [rad]
      rw [hr]
      cases he:e₀
      · have h3:=hodd 0 hj (by simp [bitAt,he])
        rw [hr] at h3
        simp [bitAt,he] at hroot ⊢
        linarith
      · simp [bitAt,he] at hroot ⊢
        linarith
  | succ j ih =>
      intro hj
      have hj' : j < n:=by omega
      have hh:=ih hj'
      have hord:=horder j hj
      rw [bitAt,rad_succ]
      cases he:bitAt e₀ (j+1)
      · have h3:=hodd (j+1) hj he
        simp
        linarith
      · simp [he] at hh ⊢
        linarith

/-- Exact source walk to a legal continuous rectangle, including all the
deterministic conditions needed for the true (1922) splitting argument. -/
theorem actual_continuous_geometry {δ:ℝ} (hδ:0 < δ) :
    ∀ᶠ w:ℝ in atTop,∀ (R lam:ℝ) (e₀:Bool) (I:List ℕ) (r b C:ℝ) (e:Bool),
      ActualWalk w δ R lam e₀ I r b C e→I≠[]→
      (if e₀ then 2*cutoffBeta w δ  ≤  R else cutoffBeta w δ  ≤  R)→
      ∀u:ℕ→ℝ,(∀j  <  I.length,lower w I j  ≤  u j  ∧  u j  ≤  upper w I j)→
      let r₀:=R+shift w
      (∀j < I.length,(4/5:ℝ)  ≤  u j  ∧  x w (pick I j)  ≤  u j+1/(log w)^2)  ∧ 
      (∀j  <  I.length,if bitAt e₀ (j+1) then 2*u j  ≤  rad r₀ u (j+1)
        else u j  ≤  rad r₀ u (j+1))  ∧ 
      (∀j ≤ I.length,0 < rad r₀ u j)  ∧ 
      (∀j ≤ I.length,shift w/2  ≤  rad r₀ u j-(R-∑i∈range j,lower w I i)  ∧ 
        rad r₀ u j-(R-∑i∈range j,lower w I i)  ≤  shift w) := by
  filter_upwards [actual_beta_width hδ,uniform_shift_budget,actual_x_bounds hδ,
    uniform_beta_precision hδ,tendsto_log_atTop.eventually_ge_atTop (10:ℝ)] with w hη hσ hx hβ hv
  intro R lam e₀ I r b C e path hne hroot u hu
  let r₀:=R+shift w
  have hv0:0 < log w:=by linarith
  have hv2:1/(log w)^2  ≤  1/10:=by
    apply (div_le_iff₀ (pow_pos hv0 _)).mpr
    nlinarith only [hv,mul_nonneg (show 0  ≤  log w-10 by linarith) hv0.le]
  obtain ⟨hmem,hord,_,_,_,_⟩:=walk_index_fields path
  have hlen:I.length  ≤  height w:=by
    induction path with
    | root=>simp
    | @step I r b C e p path hn ht hp hord hkeep _=>simp;omega
  have hwidth (p:ℕ) (hp:p∈testP w δ):
      0  ≤  betaPlus w p-betaMinus w p  ∧  betaPlus w p-betaMinus w p  ≤  width w:=by
    have hpr: p.Prime:=(hx p hp).1
    refine ⟨?_,hη p hp⟩
    rw [beta_interval_gap hv0 hpr]
    exact div_nonneg (beta_minus_pos hv0 p).le (sub_nonneg.mpr (by exact_mod_cast hpr.one_lt.le))
  have hσ1 : ((I.length:ℝ)+3)*width w  ≤  shift w :=
    (mul_le_mul_of_nonneg_right (by gcongr) hσ.2.1).trans hσ.2.2.2.1
  have hσ2 : 2*(I.length:ℝ)*width w  ≤  shift w :=
    (mul_le_mul_of_nonneg_right (by gcongr) hσ.2.1).trans hσ.2.2.2.2
  have huLow:∀j < I.length,(4/5:ℝ)  ≤  u j  ∧  x w (pick I j)  ≤  u j+1/(log w)^2:=by
    intro j hj
    have hnear:=abs_le.mp (hβ _ (hmem j hj))
    have hu' := (hu j hj).1
    change betaMinus w (pick I j)  ≤  u j at hu'
    exact ⟨by linarith only [(hx _ (hmem j hj)).2.1,hnear.1,hu',hv2],by linarith only [hnear.1,hu']⟩
  have hB0:0 < cutoffBeta w δ:=by
    unfold cutoffBeta
    exact one_div_pos.mpr (mul_pos (mul_pos JacobsthalQueue.FinalBridge226.E_pos hv0)
      (sourceV_pos _))
  have hroot' : if e₀ then 2*cutoffBeta w δ  ≤  r₀ else cutoffBeta w δ  ≤  r₀:=by
    dsimp [r₀]
    cases e₀  <;>  simp_all  <;>  linarith only [hroot,hσ.1]
  have hfirst:u 0  ≤  cutoffBeta w δ:=
    ((hu 0 (by cases I  <;>  simp_all)).2).trans (betaPlus_cap hv0 (hmem 0 (by cases I  <;>  simp_all)))
  have horder:∀j,j+1 < I.length→u (j+1)  ≤  u j:=by
    intro j hj
    exact ((hu (j+1) hj).2.trans (beta_interval_order hv0 (hord j (j+1) (by omega) hj))).trans
      (hu j (by omega)).1
  have hodd:∀j < I.length,bitAt e₀ j=false→3*u j  ≤  rad r₀ u j:=by
    intro j hj hb
    have hh:=odd_rectangle path hσ.2.1 hwidth hσ1 j hj hb
    have hu' : u j  ≤  betaPlus w (pick I j):=(hu j hj).2
    have hs : ∑i∈range j,u i  ≤  ∑i∈range j,betaPlus w (pick I i):=
      sum_le_sum fun i hi=>(hu i ((mem_range.mp hi).trans hj)).2
    unfold rad r₀
    linarith only [hh,hu',hs]
  have hdom:=continuous_domain I.length u r₀ (cutoffBeta w δ) e₀ hB0
    (fun j hj=>lt_of_lt_of_le (by norm_num) (huLow j hj).1) hfirst horder hroot' hodd
  refine ⟨huLow,hdom,?_,?_⟩
  · intro j hj
    cases j with
    | zero =>
      simp only [rad,range_zero,sum_empty,sub_zero]
      cases e₀  <;>  simp_all  <;>  linarith only [hB0,hroot']
    | succ j =>
      have hh:=hdom j (by omega)
      change 0 < rad r₀ u (j+1)
      cases he:bitAt e₀ (j+1) <;> simp [he] at hh <;>
        linarith only [hh,(huLow j (by omega)).1]
  · exact real_radius_error path hσ.2.1 hwidth hσ2 u hu

#print axioms rad_succ
#print axioms continuous_domain
#print axioms actual_continuous_geometry
end
end DotJac20261227.DayThinBetaContinuous230
