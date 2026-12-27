import DotJac20261227.Eq1911AllTerminal

namespace DotJac20261227.Eq1911Scale
open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators Topology
open OAI.Erdos970.NumberTheoryLean
open FinitePathMeasures FinitePathGeometry ArrivalKernelGeometry
open Eq1916WordRows Eq1911AllTerminal
noncomputable section

/-- The elementary all-length coefficient estimate. The same single factor
N occurs for both expansions. -/
theorem all_terminal_scale {v D M r K':ℝ} (hv:1≤v) (hD:0<D) (hM:0<M)
    (hr:M≤r) (hK0:0≤K') (hK:K'≤2*D*v^2) :
    (4*(⌈100*v⌉₊:ℝ)+1)*(K'/r)^2*(2*v^2) ≤ 3240*D^2*v^7/M^2 := by
  have hN:(⌈100*v⌉₊:ℝ)≤101*v:=by
    have h:=Nat.ceil_lt_add_one (show 0≤100*v by linarith)
    linarith
  have hN2:4*(⌈100*v⌉₊:ℝ)+1≤405*v:=by linarith
  have hr0:0<r:=hM.trans_le hr
  have hratio:K'/r≤(2*D*v^2)/M:=(div_le_div_of_nonneg_right hK hr0.le).trans
    (div_le_div_of_nonneg_left (by positivity) hM hr)
  have hratio2:(K'/r)^2≤((2*D*v^2)/M)^2:=
    (sq_le_sq₀ (div_nonneg hK0 hr0.le) (by positivity)).mpr hratio
  calc
    _ ≤ (405*v)*((2*D*v^2)/M)^2*(2*v^2) := by gcongr
    _ = _ := by ring

/-- Literal short distinct-bin bound of (1911) at outer K=Dv², with fixed
explicit C. The root-radius condition and parity are the true starting fields. -/
theorem outer_1911 {δ:ℝ} (hδ:0<δ) (hδ1:δ<1) :
    ∀ᶠ w:ℝ in atTop, ∀ (R r:ℝ) (s:State),
      let v:=Real.log w
      let D:=w^δ
      let B:=w/v
      let K:=D*v^2
      0<r → r=R+w^(-8:ℝ) → K<R → B≤r →
      B≤currentExponent (Real.log r) (s,0) →
      ((199/100:ℝ)≤ stateRatio s ∨ bit s=false) →
      (∑ n∈range (⌈100*v⌉₊+1),∑ d∈terminalProducts w D R (w^(-10:ℝ)) K (bit s) n,1/(d:ℝ)) ≤
      (3240*Real.exp 1)*D^2*v^7/B^2 := by
  have hl:∀ᶠ w:ℝ in atTop,1≤Real.log w:=Real.tendsto_log_atTop.eventually_ge_atTop 1
  filter_upwards [actual_terminal_products_sum hδ hδ1,eventually_ge_atTop (500:ℝ),hl] with w ht hw hv
  intro R r s
  dsimp only
  let v:=Real.log w
  let D:=w^δ
  let B:=w/v
  let K:=D*v^2
  intro hr hroot hRK hBr hb hs
  have hw1:1<w:=by linarith
  have hw0:=zero_lt_one.trans hw1
  have hD:1≤D:=Real.one_le_rpow hw1.le hδ.le
  have hD0:0<D:=by linarith
  have hB:0<B:=div_pos hw0 (Real.log_pos hw1)
  have hs0:0<w^(-8:ℝ):=Real.rpow_pos_of_pos hw0 _
  have hs1:w^(-8:ℝ)≤1:=Real.rpow_le_one_of_one_le_of_nonpos hw1.le (by norm_num)
  have hv2:1≤v^2:=by nlinarith
  have hK:1≤K:=by dsimp[K]; nlinarith
  have hK1:K+w^(-8:ℝ)≤2*D*v^2:=by dsimp [K] at hK ⊢; linarith
  have hBudget:K+w^(-8:ℝ)≤(2*v^2)*D:=by nlinarith only [hK1]
  have hS:1≤2*v^2:=by linarith
  have hbound:=ht R K (2*v^2) s r hr hroot hRK hS hBudget hb hs
  apply hbound.trans
  have hExp:Real.exp (101/w)≤Real.exp 1:=Real.exp_le_exp.mpr ((div_le_iff₀ hw0).mpr (by linarith))
  have hE:0≤(4*(⌈100*v⌉₊:ℝ)+1)*((K+w^(-8:ℝ))/r)^2*(2*v^2):=by positivity
  calc
    _ ≤ Real.exp 1*((4*(⌈100*v⌉₊:ℝ)+1)*((K+w^(-8:ℝ))/r)^2*(2*v^2)) := by nlinarith [mul_le_mul_of_nonneg_right hExp hE]
    _ ≤ Real.exp 1*(3240*D^2*v^7/B^2) := mul_le_mul_of_nonneg_left
      (all_terminal_scale hv hD0 hB hBr (by dsimp[K]; positivity) hK1) (Real.exp_pos _).le
    _ = _ := by ring

/-- Inner endpoint scale for the actual re-expansion radius r≥.9D. The
reference denominator is the outer threshold D, not the original B. -/
theorem inner_1912_weight_scale {v D r K':ℝ} (hv:1≤v) (hD:0<D) (hr:9/10*D≤r)
    (hK0:0≤K') (hK:K'≤2*v^6) :
    (4*(⌈100*v⌉₊:ℝ)+1)*(K'/r)^2*(2*v^2) ≤ 4000*v^15/D^2 := by
  have hv0:0<v:=by linarith
  have hM:0<(9/10:ℝ)*D:=by positivity
  have hvol:K'≤2*v^4*v^2:=by nlinarith only [hK]
  have h:=all_terminal_scale hv (pow_pos hv0 4) hM hr hK0 hvol
  apply h.trans
  apply le_of_eq
  field_simp [hD.ne']
  ring

end
end DotJac20261227.Eq1911Scale
