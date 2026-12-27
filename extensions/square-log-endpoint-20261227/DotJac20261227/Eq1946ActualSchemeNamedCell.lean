import DotJac20261227.Eq1946ActualSchemePairExact
import DotJac20261227.Eq1962SparsePrimeBin

/-! Uniform numerical geometry of the actual selected changing-prime
segment (1913), including the true thin-bin prime population. -/
namespace DotJac20261227.Eq1946ActualSchemeNamedCell
open Finset Filter Real
open scoped Topology BigOperators Classical
open DotJac20261227.Eq1946ActualSchemeBoxTransport DotJac20261227.Eq1946ActualSchemeMarkedTransport
open DotJac20261227.Eq1908OriginalGrid DotJac20261227.Eq1908SelectedCells
open DotJac20261227.Eq1908PrimeCells DotJac20261227.Eq1909ActualResiduals
open DotJac20261227.Eq1916OriginalLabels DotJac20261227.Eq1962SparsePrimeBin
open OAI.Erdos970.ErdosInversePrimeBin
noncomputable section
set_option maxHeartbeats 4000000

def cellR {w D:ℝ} {n:ℕ} (u:Word w D n) (j:Fin n):ℝ:=w^(repr u j)
def cellTheta {w D:ℝ} {n:ℕ} (u:Word w D n) (j:Fin n):ℝ:=(upper w D (u j)-repr u j)*log w
def cellXi {w D:ℝ} {n:ℕ} (u:Word w D n) (j:Fin n):ℝ:=exp (cellTheta u j)-1
def cellAlpha {w D:ℝ} {n:ℕ} (u:Word w D n) (j:Fin n):ℝ:=log (cellR u j)/w

theorem cell_endpoint {w D:ℝ} (hw:1<w) {n:ℕ} (u:Word w D n) (j:Fin n):
    w^(upper w D (u j))=(1+cellXi u j)*cellR u j := by
  unfold cellXi cellR cellTheta
  rw [show 1+(exp ((upper w D (u j)-repr u j)*log w)-1)=exp ((upper w D (u j)-repr u j)*log w) by ring]
  rw [rpow_def_of_pos (zero_lt_one.trans hw),rpow_def_of_pos (zero_lt_one.trans hw),←exp_add]
  congr 1
  ring

theorem named_prime_bin_eq {w D:ℝ} (hw:1<w) (hg:w^(-20:ℝ)≤w-D*log w)
    {n:ℕ} (u:Word w D n) (j:Fin n):
    designatedBin u j=primeBin (cellR u j) (cellXi u j) := by
  have hR:0<cellR u j:=rpow_pos_of_pos (zero_lt_one.trans hw) _
  have hθ : 0≤cellTheta u j:=(show 0≤w^(-20:ℝ)/2 by positivity).trans (cells_fit hw hg (u j)).2.2.1
  have hxi:0≤cellXi u j:=by unfold cellXi;linarith [one_le_exp_iff.mpr hθ]
  ext p
  rw [mem_primeBin hR.le hxi]
  change p∈actualBin w (repr u j) (upper w D (u j)) ↔ _
  rw [actual_bin_mem hw,cell_endpoint hw]
  rfl

/-- Integer population upper bound on the original real half-open bin,
including the potentially nonintegral endpoints. -/
theorem prime_bin_card_upper {R ξ:ℝ} (hR:0<R) (hξ:0≤ξ):
    ((primeBin R ξ).card:ℝ)≤ ξ*R+1 := by
  let L:=⌊R⌋₊
  let U:=⌊(1+ξ)*R⌋₊
  have hRU : R≤(1+ξ)*R:=by nlinarith [mul_nonneg hξ hR.le]
  have hLU:L≤U:=Nat.floor_mono hRU
  have hsub:primeBin R ξ⊆Ioc L U:=by
    intro p hp
    obtain ⟨hpr,hl,hu⟩:=(mem_primeBin hR.le hξ p).mp hp
    exact mem_Ioc.mpr ⟨by
      by_contra! h
      exact (not_lt_of_ge ((Nat.le_floor_iff' hpr.ne_zero).mp h)) hl,
      (Nat.le_floor_iff' hpr.ne_zero).mpr hu⟩
  have hc:((primeBin R ξ).card:ℝ)≤((U-L:ℕ):ℝ):=by
    exact_mod_cast (card_le_card hsub).trans_eq (Nat.card_Ioc L U)
  rw [Nat.cast_sub hLU] at hc
  have hU:(U:ℝ)≤(1+ξ)*R:=Nat.floor_le (by positivity)
  have hL:R<(L:ℝ)+1:=Nat.lt_floor_add_one _
  nlinarith only [hc,hU,hL]

theorem xi_bounds {θ ξ w:ℝ} (hw:100≤w)
    (hθlo:1/(2*w^20)≤θ) (hθhi:θ≤1/w^20) (hξ:ξ=exp θ-1):
    0<ξ ∧ 1/(2*w^20)≤ξ ∧ ξ≤2/w^20 := by
  have hw0:0<w:=by linarith
  have hwp:(2:ℝ)≤w^20:=by
    calc
      _≤w:=by linarith
      _≤_:=le_self_pow₀ (by linarith : 1≤w) (by norm_num)
  have hθ0:0<θ:=(by positivity : 0<1/(2*w^20)).trans_le hθlo
  have hθ2:θ≤1/2:=hθhi.trans (one_div_le_one_div_of_le (by norm_num) hwp)
  have hLow:θ≤ξ:=by rw [hξ];linarith [add_one_le_exp θ]
  have hx:0<1+2*θ:=by positivity
  have hinv:=log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at hinv
  have hfrac:θ≤1-(1+2*θ)⁻¹:=by
    rw [show 1-(1+2*θ)⁻¹=2*θ/(1+2*θ) by field_simp;ring]
    apply (le_div_iff₀ hx).mpr
    nlinarith only [mul_nonneg hθ0.le (show 0≤1-2*θ by linarith)]
  have hlog:θ≤log (1+2*θ):=by linarith
  have hE:=exp_le_exp.mpr hlog
  rw [exp_log hx] at hE
  refine ⟨hθ0.trans_le hLow,hθlo.trans hLow,?_⟩
  rw [hξ]
  calc
    _≤2*θ:=by linarith
    _≤2/w^20:=by rw [show 2/w^20=2*(1/w^20) by ring];exact mul_le_mul_of_nonneg_left hθhi (by norm_num)
/-- True moving (1913) prime sample and scale constants required by
Lemma 233 and the actual small and large H prime-input theorems. -/
theorem named_cell_geometry {δ:ℝ} (_hδ:0<δ) (hδ':δ<1):
    ∀ᶠ w:ℝ in atTop,∀n:ℕ,∀u:Word w (w^δ) n,∀j:Fin n,designatedOK u j →
      let R:=cellR u j
      let θ:=cellTheta u j
      let ξ:=cellXi u j
      let α:=cellAlpha u j
      let P:=designatedBin u j
      P=primeBin R ξ ∧ w^200≤R ∧ 128≤log R ∧
      w/(100000*(log w)^2)≤log R ∧ log R≤w/100 ∧
      0<α ∧ 3/α≤w^4 ∧
      1/(2*w^20)≤θ ∧ θ≤1/w^20 ∧
      0<ξ ∧ 1/(2*w^20)≤ξ ∧ ξ≤2/w^20 ∧
      R/w^22≤(P.card:ℝ) ∧ (P.card:ℝ)≤R/w^19 := by
  obtain ⟨R0,hR0,hp⟩:=prime_bin_lower
  have hs:=(isLittleO_log_rpow_rpow_atTop (3:ℝ) (show 0<(1:ℝ) by norm_num)).bound
    (show 0<(1/20000000:ℝ) by norm_num)
  filter_upwards [tendsto_log_atTop.eventually hp,gap_eventually hδ',
    hs,eventually_ge_atTop (1000:ℝ),eventually_ge_atTop R0,tendsto_log_atTop.eventually_ge_atTop (1:ℝ)] with w hprime hg hs hw hW0 hv
  intro n u j hname
  dsimp only
  let a:=repr u j
  let b:=upper w (w^δ) (u j)
  let R:=cellR u j
  let θ:=cellTheta u j
  let ξ:=cellXi u j
  let α:=cellAlpha u j
  let P:=designatedBin u j
  let v:=log w
  have hw1:1<w:=by linarith
  have hw0:0<w:=by linarith
  have hv0:0<v:=by linarith
  obtain ⟨hlo,hhi⟩:=hname
  have ha : w/(100000*v^3)≤a:=by
    convert hlo using 1
    field_simp
    ring
  have halarge:(200:ℝ)≤a:=by
    have hs':v^3≤w/20000000:=by
      simpa only [v,show (3:ℝ)=(3:ℕ) by norm_num,rpow_natCast,rpow_one,Real.norm_eq_abs,
        abs_of_nonneg (show 0≤v^3 by positivity),abs_of_pos hw0,div_eq_mul_inv,one_mul,mul_comm] using hs
    exact ((le_div_iff₀ (show 0<100000*v^3 by positivity)).mpr (by nlinarith only [hs'])).trans ha
  have hR0':0<R:=rpow_pos_of_pos hw0 _
  have hRlower:w^200≤R:=by
    rw [←rpow_natCast w 200]
    exact rpow_le_rpow_of_exponent_le hw1.le halarge
  have hRw:w≤R:=(le_self_pow₀ hw1.le (by norm_num)).trans hRlower
  have hlogR:log R=a*v:=log_rpow hw0 a
  have hloglo:w/(100000*v^2)≤log R:=by
    rw [hlogR]
    calc
      _=(w/(100000*v^3))*v:=by field_simp
      _≤_:=mul_le_mul_of_nonneg_right ha hv0.le
  have hloghi:log R≤w/100:=by
    rw [hlogR]
    have hp:=mul_le_mul_of_nonneg_right hhi hv0.le
    change a*v≤(w/v/100)*v at hp
    rwa [show w/v/100*v=w/100 by field_simp] at hp
  have hlog128:128≤log R:=by
    rw [hlogR]
    nlinarith only [mul_le_mul_of_nonneg_right halarge hv0.le,hv]
  have hα0:0<α:=div_pos (by linarith) hw0
  have haα:1/(100000*v^2)≤α:=by
    apply (le_div_iff₀ hw0).mpr
    rw [one_div,mul_comm,←div_eq_mul_inv]
    exact hloglo
  have h3a:3/α≤w^4:=by
    have hh:3/α≤3*(100000*v^2):=by
      rw [show 3*(100000*v^2)=3/(1/(100000*v^2)) by field_simp]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) haα
    have hvw:v≤w:=by linarith [log_le_sub_one_of_pos hw0]
    refine hh.trans ?_
    calc
      _≤300000*w^2:=by have h:=pow_le_pow_left₀ hv0.le hvw 2;nlinarith only [h]
      _≤w^2*w^2:=mul_le_mul_of_nonneg_right (by nlinarith only [hw,mul_le_mul_of_nonneg_right hw hw0.le]) (sq_nonneg w)
      _=_:=by ring
  obtain ⟨_,_,hθlo,hθhi,_⟩:=cells_fit hw1 hg (u j)
  rw [show w^(-20:ℝ)=1/w^20 by rw [rpow_neg hw0.le,show (20:ℝ)=(20:ℕ) by norm_num,rpow_natCast,one_div]] at hθlo hθhi
  have hθlo':1/(2*w^20)≤θ:=by
    change 1/(2*w^20)≤(b-a)*log w
    rw [show 1/(2*w^20)=1/w^20/2 by ring]
    exact hθlo
  have hθhi':θ≤1/w^20:=hθhi
  obtain ⟨hξ0,hξlo,hξhi⟩:=xi_bounds (by linarith : 100≤w) hθlo' hθhi' rfl
  have hwp:(2:ℝ)≤w^20:=(by linarith : (2:ℝ)≤w).trans (le_self_pow₀ hw1.le (by norm_num))
  have hξ1:ξ≤1:=hξhi.trans ((div_le_one (pow_pos hw0 _)).mpr hwp)
  have hpbin:=named_prime_bin_eq hw1 hg u j
  have hPlo: R/w^22≤(P.card:ℝ):=by
    have hp:=hprime R ξ (hW0.trans hRw) hξ0 hξ1 (by rw [exp_log hw0];exact hloglo)
      (by rw [exp_log hw0];exact (one_div_le_one_div_of_le (by positivity) (by nlinarith only [pow_pos hw0 20])).trans hξlo)
    rw [←hpbin] at hp
    refine le_trans ?_ hp
    have hlogPos : 0<log R:=by linarith
    have htmp:R/w^22≤(1/4:ℝ)*((1/(2*w^20))*R/(log R)):=by
      rw [show (1/4:ℝ)*((1/(2*w^20))*R/(log R))=R/(8*w^20*log R) by field_simp;norm_num]
      apply div_le_div_of_nonneg_left hR0'.le (by positivity)
      calc
        _≤8*w^20*w:=by gcongr;linarith only [hloghi,hw0]
        _≤w^20*w^2:=by nlinarith only [mul_le_mul_of_nonneg_right (show (8:ℝ)≤w by linarith) (pow_nonneg hw0.le 21)]
        _=w^22:=by ring
    exact htmp.trans (by gcongr; exact hξlo)
  have hPhi:(P.card:ℝ)≤R/w^19:=by
    change ((designatedBin u j).card:ℝ)≤R/w^19
    rw [hpbin]
    calc
      _≤ξ*R+1:=prime_bin_card_upper hR0' hξ0.le
      _≤(2/w^20)*R+1:=by gcongr; exact hξhi
      _≤(3/w^20)*R:=by
        have hwR:w^20≤R:=(pow_le_pow_right₀ hw1.le (by norm_num : 20≤200)).trans hRlower
        have hh:1≤R/w^20:=(one_le_div (pow_pos hw0 _)).mpr hwR
        calc
          _≤(2/w^20)*R+R/w^20:=add_le_add le_rfl hh
          _=_:=by ring
      _≤R/w^19:=by
        apply (le_div_iff₀ (pow_pos hw0 _)).mpr
        rw [show (3/w^20)*R*w^19=3*R/w by field_simp]
        apply (div_le_iff₀ hw0).mpr
        rw [mul_comm R w]
        exact mul_le_mul_of_nonneg_right (by linarith : (3:ℝ)≤w) hR0'.le
  exact ⟨hpbin,hRlower,hlog128,hloglo,hloghi,hα0,h3a,hθlo',hθhi',hξ0,hξlo,hξhi,hPlo,hPhi⟩

end
end DotJac20261227.Eq1946ActualSchemeNamedCell
