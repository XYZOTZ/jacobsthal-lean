import DotJac20261227.CloudRecordCross177
import DotJac20261227.Eq1908SelectedCells
import DotJac20261227.CloudStopGridPath177

open Finset Real Filter
open scoped BigOperators Topology
namespace DotJac20261227.CloudBigRecordCell177
open DotJac20261227.DayStopPolicy177 DotJac20261227.DaySourceGrid170
open DotJac20261227.MorningEqualLogBins170 DotJac20261227.PrimeNearFull177
open DotJac20261227.Eq1908SelectedCells DotJac20261227.Eq1908PrimeCells
open DotJac20261227.MorningStopCertifiedPath177 DotJac20261227.CloudRecordCross177
open DotJac20261227.MorningStopScales177 DotJac20261227.MorningStopGroup177
open OAI.Erdos970.ErdosPrimeInputs.PrimeEndpoints
open OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
noncomputable section
open Classical
set_option maxHeartbeats 2000000

/-- The original true numbered prime population is also precisely the
half-open actual harmonic-measure cell. Both are integer prime sets. -/
theorem record_cell_eq_harmonic {w δ:ℝ} (hw:1<w) (i:ℕ) :
    binPopulation w δ i=actualBin w (labelAt w δ i) (labelAt w δ (i+1)) := by
  let x:=edge w δ i
  let y:=edge w δ (i+1)
  let a:=labelAt w δ i
  let b:=labelAt w δ (i+1)
  have hx:0<x:=exp_pos _
  have hy:0<y:=exp_pos _
  have hw0:0<w:=lt_trans zero_lt_one hw
  have hv:0<log w:=log_pos hw
  have hX:w^a=x:=by
    change w^(log x/log w)=x
    rw [rpow_def_of_pos hw0,mul_comm,div_mul_cancel₀ _ hv.ne',exp_log hx]
  have hY:w^b=y:=by
    change w^(log y/log w)=y
    rw [rpow_def_of_pos hw0,mul_comm,div_mul_cancel₀ _ hv.ne',exp_log hy]
  ext p
  change p∈primePopulation y (y-x) ↔ p∈actualBin w a b
  rw [mem_primePopulation_iff hy.le]
  unfold actualBin
  simp only [mem_filter,Nat.mem_primesLE,hY]
  constructor
  · rintro ⟨hp,hL,hU⟩
    have hp0:(0:ℝ)<p:=by exact_mod_cast hp.pos
    have hL':x<(p:ℝ):=by linarith
    refine ⟨⟨(Nat.le_floor_iff' hp.ne_zero).mpr hU,hp⟩,?_⟩
    change a<log (p:ℝ)/log w ∧ log (p:ℝ)/log w≤b
    exact ⟨div_lt_div_of_pos_right ((log_lt_log_iff hx hp0).mpr hL') hv,
      div_le_div_of_nonneg_right (log_le_log hp0 hU) hv.le⟩
  · rintro ⟨⟨hU,hp⟩,hI⟩
    have hp0:(0:ℝ)<p:=by exact_mod_cast hp.pos
    have hU':(p:ℝ)≤y:=(Nat.le_floor_iff' hp.ne_zero).mp hU
    change log x/log w<log (p:ℝ)/log w ∧ log (p:ℝ)/log w≤log y/log w at hI
    have hL:log x<log (p:ℝ):=(div_lt_div_iff_of_pos_right hv).mp hI.1
    have hL':x<(p:ℝ):=(log_lt_log_iff hx hp0).mp hL
    exact ⟨hp,by linarith,hU'⟩

/-- True actual large numbered cells have ample integer cardinality and
a uniform lower harmonic mass. Their p-weight varies by ≤1.001. -/
theorem large_record_cell {δ α:ℝ} (hδ':δ<1) (hα:0<α) :
    ∀ᶠ w:ℝ in atTop, ∀ i<count w δ,w^α≤labelAt w δ i →
      let B:=binPopulation w δ i
      let x:=edge w δ i
      0<x ∧
      (∀ p∈B,p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)≤(1001/1000:ℝ)*x ∧ w^2000≤(p:ℝ)) ∧
      1/(4*w^21)≤∑ p∈B,1/(p:ℝ) ∧ 100*w≤(B.card:ℝ) := by
  filter_upwards [eventual_grid hδ',actual_cell_relative (δ:=α) hα (A:=1) (by norm_num),
    (tendsto_rpow_atTop hα).eventually_ge_atTop (2000:ℝ),
    eventually_ge_atTop (1000:ℝ)] with w hg hc hαbig hw
  intro i hi ha
  dsimp only
  let x:=edge w δ i
  let y:=edge w δ (i+1)
  let a:=labelAt w δ i
  let b:=labelAt w δ (i+1)
  let B:=binPopulation w δ i
  have hw1:1<w:=by linarith
  have hw0:0<w:=lt_trans zero_lt_one hw1
  have hv:0<log w:=log_pos hw1
  have hx:0<x:=exp_pos _
  have hy:0<y:=exp_pos _
  have hwidth:1/(2*w^20)≤log y-log x ∧ log y-log x≤1/w^20:=(hg.2 i hi).2.2
  have hwidthEq:(b-a)*log w=log y-log x:=by
    change (log y/log w-log x/log w)*log w=log y-log x
    rw [←sub_div,div_mul_cancel₀ _ hv.ne']
  have hab':a≤b:=(sub_nonneg.mp ((nonneg_of_mul_nonneg_left (by rw [hwidthEq]; exact (by positivity : 0≤1/(2*w^20)).trans hwidth.1) hv) : 0≤b-a))
  have hlogedge (j:ℕ):log (edge w δ j)=lo w δ+(j:ℝ)*step w δ:=by simp [edge]
  have hstep:0≤ step w δ:=by
    have h:1/(2*w^20)≤log (edge w δ (0+1))-log (edge w δ 0):=(hg.2 0 hg.1).2.2.1
    rw [hlogedge,hlogedge] at h
    norm_num at h
    exact (by positivity : 0≤(w^20)⁻¹*(1/2:ℝ)).trans h
  have hyMax:y≤exp w:=by
    rw [←grid_end hg.1]
    exact edges_mono hstep hi
  have hend:b*log w≤w:=by
    change (log y/log w)*log w≤w
    rw [div_mul_cancel₀ _ hv.ne']
    simpa only [log_exp] using log_le_log hy hyMax
  have hwidth':w^(-20:ℝ)/2≤(b-a)*log w:=by
    rw [hwidthEq,rpow_neg hw0.le,show (20:ℝ)=((20:ℕ):ℝ) by norm_num,rpow_natCast]
    convert hwidth.1 using 1
    ring
  have ha0:0<a:=(rpow_pos_of_pos hw0 α).trans_le ha
  let I:=log b-log a
  have hI:w^(-21:ℝ)/2≤I:=cell_reference_min hw1 ha0 hab' hwidth' hend
  have hbmass:(∑ p∈B,1/(p:ℝ))=harmonicMass w false true a b:=by
    change (∑ p∈binPopulation w δ i,1/(p:ℝ))=_
    rw [record_cell_eq_harmonic hw1,actualBin_mass]
  have hRel:=hc a b ha hab' hwidth' hend
  have hInv:w^(-(1:ℝ))≤1/2:=by rw [rpow_neg_one];simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<2) (by linarith : 2≤w)
  have hMass:(1/(4*w^21):ℝ)≤∑ p∈B,1/(p:ℝ):=by
    rw [hbmass]
    have hI0:0≤I:=sub_nonneg.mpr (log_le_log ha0 hab')
    change |harmonicMass w false true a b-I|≤w^(-(1:ℝ))*I at hRel
    have hhalf:I/2≤harmonicMass w false true a b:=by
      linarith only [(abs_le.mp hRel).1,mul_le_mul_of_nonneg_right hInv hI0]
    have hle:=div_le_div_of_nonneg_right hI (show 0≤(2:ℝ) by norm_num)
    rw [rpow_neg hw0.le,show (21:ℝ)=((21:ℕ):ℝ) by norm_num,rpow_natCast] at hle
    convert hle.trans hhalf using 1
    ring
  have hX:w^a=x:=by
    change w^(log x/log w)=x
    rw [rpow_def_of_pos hw0,mul_comm,div_mul_cancel₀ _ hv.ne',exp_log hx]
  have hnarrow:y≤(1001/1000:ℝ)*x:=by
    have hl:=log_le_sub_one_of_pos (show 0<(1000/1001:ℝ) by norm_num)
    rw [show (1000/1001:ℝ)=1/(1001/1000) by norm_num,log_div (by norm_num : (1:ℝ)≠0) (by norm_num : (1001/1000:ℝ)≠0),log_one,zero_sub] at hl
    have hL:log (1001/1000:ℝ)≥1/1001:=by linarith
    have hpow:1001≤w^20:=(by norm_num : (1001:ℝ)≤1000^20).trans (pow_le_pow_left₀ (by norm_num) hw 20)
    have hwInv:1/w^20≤(1/1001:ℝ):=one_div_le_one_div_of_le (by norm_num) hpow
    apply (log_le_log_iff hy (by positivity)).mp
    rw [log_mul (by norm_num : (1001/1000:ℝ)≠0) hx.ne']
    linarith only [hwidth.2,hwInv,hL]
  have hHuge:w^2000≤x:=by
    rw [←hX,←rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hw1.le (hαbig.trans ha)
  have hPr (p:ℕ)(hp:p∈B):p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)≤(1001/1000:ℝ)*x ∧ w^2000≤(p:ℝ):=by
    obtain ⟨hpr,hL,hU⟩:=(mem_primePopulation_iff hy.le).mp hp
    have hL':x≤(p:ℝ):=by linarith
    exact ⟨hpr,hL',hU.trans hnarrow,hHuge.trans hL'⟩
  have hMassUp:(∑ p∈B,1/(p:ℝ))≤(B.card:ℝ)/w^2000:=by
    calc
      _≤∑ p∈B,1/w^2000:=sum_le_sum fun p hp=>one_div_le_one_div_of_le (pow_pos hw0 _) (hPr p hp).2.2.2
      _=_:=by simp [div_eq_mul_inv]
  have hCard:100*w≤(B.card:ℝ):=by
    have h:= (le_div_iff₀ (pow_pos hw0 2000)).mp (hMass.trans hMassUp)
    have hpow:400*w^22≤w^2000:=by
      calc
        _≤w^9*w^22:=mul_le_mul_of_nonneg_right
          ((by norm_num : (400:ℝ)≤1000^9).trans (pow_le_pow_left₀ (by norm_num) hw 9)) (by positivity)
        _=w^31:=by ring
        _≤w^2000:=pow_le_pow_right₀ hw1.le (by norm_num)
    have hlow:100*w≤1/(4*w^21)*w^2000:=by
      rw [div_mul_eq_mul_div,one_mul]
      apply (le_div_iff₀ (show 0<4*w^21 by positivity)).mpr
      -- rearrange the single denominator explicitly
      convert hpow using 1; ring
    exact hlow.trans h
  exact ⟨hx,hPr,hMass,hCard⟩

#print axioms record_cell_eq_harmonic
#print axioms large_record_cell
end
end DotJac20261227.CloudBigRecordCell177
