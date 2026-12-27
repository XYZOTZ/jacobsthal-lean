import DotJac20261227.DayInnerRelative170
import DotJac20261227.DayInnerShift1912

open Finset Real
open scoped BigOperators
namespace DotJac20261227.DayInnerLossSum1912
open DotJac20261227.DayPathFamilies170 DotJac20261227.DayFirstStop170
open DotJac20261227.DayOuterModel170 DotJac20261227.DayLossPartition170
open DotJac20261227.DayTrueLocalLoss170 DotJac20261227.DayInnerRelative170
open DotJac20261227.DayInnerPoint1912 DotJac20261227.DayOuter1893
open OAI.Erdos970.NumberTheoryLean
noncomputable section
open Classical

/-- Even the crude global inner mass w² safely absorbs the actual
large-radius exponential decay. No asymptotic power is chosen depending
on the node or on the finite number of visits. -/
theorem inner_high_scalar {w δ : ℝ} (hw : 1<w) (hδ : δ≤1)
    (hv : 1536≤log w) :
    w^2*exp (-(log w)^2/384) ≤ (log w)^15/(w^δ)^2 := by
  let v:=log w
  change 1536≤v at hv
  have hw0 : 0<w := zero_lt_one.trans hw
  have hv0 : 0<v := by linarith only [hv]
  have hD : 0<w^δ := rpow_pos_of_pos hw0 _
  apply (le_div_iff₀ (sq_pos_of_pos hD)).mpr
  have hp : (2+2*δ)*v-v^2/384≤0 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hδ) hv0.le,
      mul_nonneg (sub_nonneg.mpr hv) hv0.le]
  have hw2 : w^2=exp (2*v) := by
    rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,exp_nat_mul,show exp v=w from exp_log hw0]
  have hD2 : (w^δ)^2=exp (2*δ*v) := by
    rw [rpow_def_of_pos hw0,←exp_nat_mul]
    congr 1
    ring
  calc
    _ = exp ((2+2*δ)*v-v^2/384) := by
      change w^2*exp (-v^2/384)*(w^δ)^2=_
      rw [hw2,hD2,←exp_add,←exp_add]
      congr 1
      ring
    _≤ exp 0 := exp_le_exp.mpr hp
    _=1 := exp_zero
    _≤v^15 := one_le_pow₀ (by linarith only [hv])

/-- Exact second-tree loss, per mass of the outer selected prefix.
The two weights on the right refer to the *same* reachable inner states.
In particular the outer product is never counted a second time. -/
theorem relative_inner_loss_bound (Y : ℕ) (M E κ w δ : ℝ) (low s₀ Q₀ : Finset ℕ)
    (A : ℕ→ℤ) (R : StateRef) (rows : Rows) (hrows : ∀ s Q,rows s Q⊆Q)
    (e₀ : Bool) (hM : 0<M) (hpr : ∀ p∈s₀∪Q₀,p.Prime) (hdis : Disjoint s₀ Q₀)
    (hw : 1<w) (hδ : δ≤1) (hv : 1536≤log w)
    (CWeight CSmall CHigh : ℝ) (hsmall : 0≤CSmall) (hhigh : 0≤CHigh) :
    let v:=log w
    let D:=w^δ
    let H:=visit (fun _ _=>false) rows false Q₀.card s₀ Q₀ e₀
    let radius:=fun a : State=>R a.1 a.2.1 a.2.2
    let df:=defect Y M E v κ low A R
    (∑ a∈H.filter (fun a=>radius a≤v^6),weight (a.1\s₀))≤CWeight*v^15/D^2 →
    (∑ a∈H,weight (a.1\s₀))≤w^2 →
    (∀ a∈H,radius a≤v^6 → df a≤CSmall) →
    (∀ a∈H,v^6<radius a → df a≤CHigh*exp (-v^2/384)) →
    let r:=ref M E v κ low R
    let b:=baseRef M E v κ low R
    (eval Y low A r b (fun _ _=>false) rows Q₀.card s₀ Q₀ e₀).2/mass M s₀ ≤
      (CSmall*CWeight+CHigh)*v^15/D^2 := by
  intro v D H radius df hW hTot hLo hHi r b
  have hε0 : 0≤ CHigh*exp (-v^2/384) := mul_nonneg hhigh (exp_pos _).le
  have hsum :
      (∑ a∈H,weight (a.1\s₀)*df a)≤
      CSmall*(∑ a∈H.filter (fun a=>radius a≤v^6),weight (a.1\s₀))+
      (CHigh*exp (-v^2/384))*(∑ a∈H,weight (a.1\s₀)) := by
    have h := sum_le_sum (s:=H)
      (f:=fun a=>weight (a.1\s₀)*df a)
      (g:=fun a=>(if radius a≤v^6 then CSmall*weight (a.1\s₀) else 0)+
        (CHigh*exp (-v^2/384))*weight (a.1\s₀))
      (fun a ha=>by
        by_cases h : radius a≤v^6
        · rw [ite_eq_left h]
          nlinarith only [mul_le_mul_of_nonneg_left (hLo a ha h) (weight_nonneg (a.1\s₀)),
            mul_nonneg hε0 (weight_nonneg (a.1\s₀))]
        · rw [ite_eq_right h,zero_add]
          simpa only [mul_comm (CHigh*exp (-v^2/384))] using
            mul_le_mul_of_nonneg_left (hHi a ha (lt_of_not_ge h)) (weight_nonneg (a.1\s₀)))
    rw [sum_add_distrib,←sum_filter,←mul_sum,←mul_sum] at h
    exact h
  have hr : (eval Y low A r b (fun _ _=>false) rows Q₀.card s₀ Q₀ e₀).2/mass M s₀ =
      ∑ a∈H,weight (a.1\s₀)*df a :=
    relative_loss_sum Y M E v κ low s₀ Q₀ A R (fun _ _=>false) rows hrows Q₀.card e₀ hM hpr hdis
  rw [hr]
  calc
    _≤_ := hsum
    _≤CSmall*(CWeight*v^15/D^2)+(CHigh*exp (-v^2/384))*w^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hW hsmall) (mul_le_mul_of_nonneg_left hTot hε0)
    _≤CSmall*(CWeight*v^15/D^2)+CHigh*(v^15/D^2) := by
      have h := mul_le_mul_of_nonneg_left (inner_high_scalar hw hδ hv) hhigh
      nlinarith only [h]
    _=_ := by ring

/-- Scalar price of returning from the genuine unshifted inner root to
the outer parameter; n≤100v is deliberately not used. -/
theorem actual_shift_scalar {W κ D v gap L : ℝ}
    (hW : 0≤W) (_hκ : 0≤κ) (hκ' : κ≤2)
    (hD : 0<D) (hv : 1≤v) {β : ℝ} (hβ : D/2≤β)
    (hgap : |gap|≤L*v) :
    2*W*κ/β^2*|gap| ≤ (16*W*L)*v^15/D^2 := by
  have hv0 : 0<v := by linarith
  have hβ0 : 0<β := by linarith
  have hL0 : 0≤L := by
    apply nonneg_of_mul_nonneg_left (le_trans (abs_nonneg gap) hgap) hv0
  have hβinv : 1/β^2≤4/D^2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hβ0) (sq_pos_of_pos hD)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hβ) (show 0≤β+D/2 by linarith)]
  have hvpow : v≤v^15 := le_self_pow₀ hv (by norm_num)
  calc
    _=(2*W)*κ*(1/β^2)*|gap| := by ring
    _≤(2*W)*2*(4/D^2)*(L*v) := by gcongr
    _=(16*W*L)*v/D^2 := by ring
    _≤_ := by gcongr

end
end DotJac20261227.DayInnerLossSum1912