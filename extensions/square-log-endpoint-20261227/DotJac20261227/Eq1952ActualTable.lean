import DotJac20261227.Eq1952RationalTable

namespace DotJac20261227.Eq1952ActualTable
open Set Finset Filter Real
open scoped BigOperators Topology
open OAI.Erdos970 ErdosPrimeInputs.HarmonicPrimeMeasure
open DotJac20261227.Eq1952RationalTable DotJac20261227.Eq1909ActualResiduals
open DotJac20261227.Eq1908PrimeCells DotJac20261227.Eq1908SelectedCells
noncomputable section
open Classical

def density (w:ℝ):ℝ:=1/(32768*w^66)
def Z (w:ℝ):ℝ:=Real.exp (w/(Real.log w)^5)
def sourceTable (w a Qplus:ℝ) (P:Finset ℕ) (A:ℕ→ℤ):Finset MorningStopTrace177.Fraction:=
  originalTable P A (Qplus*(w^a)*(Z w)^10) ((w^a)*(Z w)^10) (density w)

/-- The varying (1913) lower endpoint, with the actual thin (1908)
closed-right cell and pinned harmonic PNT, contains more than w^300
genuine primes, uniformly in the endpoint exponent. No fixed α or ξ. -/
theorem actual_pool_large {δ:ℝ} (hδ:0<δ):
    ∀ᶠ w:ℝ in atTop,∀ a b:ℝ,w^δ≤a→a≤b→
      w/(100000*(log w)^3)≤a →
      w^(-20:ℝ)/2≤(b-a)*log w → b*log w≤w →
      w^300≤((actualBin w a b).card:ℝ) := by
  have hsmall:=(isLittleO_log_rpow_rpow_atTop (3:ℝ) (show 0<(1:ℝ) by norm_num)).bound
    (show 0<(1/40000000:ℝ) by norm_num)
  filter_upwards [hsmall,actual_cell_relative hδ (A:=1) (by norm_num),
    eventually_ge_atTop (4:ℝ),tendsto_log_atTop.eventually_ge_atTop (1:ℝ)] with w hs hp hw4 hv1
  intro a b hD hab hα hmin hend
  have hw:1<w:=by linarith
  have hw0:=zero_lt_one.trans hw
  have hv:=log_pos hw
  have hsmall':(log w)^3≤w/40000000 :=by
    simpa only [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast,rpow_one,Real.norm_eq_abs,
      abs_of_nonneg (show 0≤(log w)^3 by positivity),abs_of_pos hw0,div_eq_mul_inv,one_mul,mul_comm] using hs
  have ha400:(400:ℝ)≤a:=by
    have hh:(400:ℝ)≤w/(100000*(log w)^3):=(le_div_iff₀ (by positivity)).mpr (by nlinarith only [hsmall'])
    exact hh.trans hα
  have ha0:0<a:=by linarith
  have hR:w^(400:ℝ)≤w^a:=rpow_le_rpow_of_exponent_le hw.le ha400
  have hvol:=cell_reference_min hw ha0 hab hmin hend
  have herr:=hp a b hD hab hmin hend
  have hL:0≤log b-log a:= (by positivity : 0≤w^(-21:ℝ)/2).trans hvol
  have hinv:w^(-1:ℝ)≤1/2:=by
    rw [Real.rpow_neg_one]
    simpa only [one_div] using (inv_anti₀ (show (0:ℝ)<2 by norm_num) (show (2:ℝ)≤w by linarith))
  have hm:w^(-21:ℝ)/4≤harmonicMass w false true a b:=by
    have hx:=mul_le_mul_of_nonneg_right hinv hL
    nlinarith only [hvol,(abs_le.mp herr).1,hx]
  let P:=actualBin w a b
  have hmass:harmonicMass w false true a b≤(P.card:ℝ)/(w^a):=by
    rw [←actualBin_mass]
    calc
      _≤∑p∈P,1/(w^a):=sum_le_sum (fun p hp=>
        one_div_le_one_div_of_le (rpow_pos_of_pos hw0 _) ((actual_bin_mem hw a b p).mp hp).2.1.le)
      _=_:=by simp only [sum_const,nsmul_eq_mul,div_eq_mul_inv,one_mul]
  have hcard:w^a*(w^(-21:ℝ)/4)≤(P.card:ℝ):=by
    have hh: w^(-21:ℝ)/4≤(P.card:ℝ)/(w^a):=hm.trans hmass
    simpa only [mul_comm] using (le_div_iff₀ (rpow_pos_of_pos hw0 _)).mp hh
  have hp79:(4:ℝ)≤w^(79:ℝ):=hw4.trans (by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hw.le (show (1:ℝ)≤79 by norm_num))
  calc
    _ = w^(300:ℝ):=(Real.rpow_natCast w 300).symm
    _ ≤ w^(379:ℝ)/4:=by
      rw [show (379:ℝ)=300+79 by norm_num,Real.rpow_add hw0]
      exact (le_div_iff₀ (by norm_num)).mpr (mul_le_mul_of_nonneg_left hp79 (rpow_pos_of_pos hw0 _).le)
    _ = w^(400:ℝ)*(w^(-21:ℝ)/4):=by
      rw [←mul_div_assoc,←Real.rpow_add hw0]
      norm_num
    _ ≤ w^a*(w^(-21:ℝ)/4):=mul_le_mul_of_nonneg_right hR (by positivity)
    _ ≤ _:=hcard

/-- The exact paper density c=σ w^-60 / 2^15 and the auxiliary selection
size ceil(2/c) have the required uniform w^67 bound. -/
theorem selection_size {w:ℝ} (hw:65537≤w):
    0<density w ∧ (⌈2/density w⌉₊:ℝ)≤w^67 := by
  have hw0:0<w:=by linarith
  have hw1:1≤w:=by linarith
  have hd:0<density w:=by unfold density;positivity
  have he:2/density w=65536*w^66:=by unfold density;field_simp;ring
  have hceil:=Nat.ceil_lt_add_one (show 0≤2/density w by positivity)
  rw [he] at hceil
  have hW:1≤w^66:=one_le_pow₀ hw1
  refine ⟨hd,?_⟩
  rw [he]
  calc
    _≤65536*w^66+1:=hceil.le
    _≤65537*w^66:=by linarith
    _≤w*w^66:=mul_le_mul_of_nonneg_right hw (by positivity)
    _=w^67:=by ring

/-- Actual original (1952) table cardinal, including the moving α and
thin prime cell. The only remaining scalar geometric premise here is the
loose true-product bound Qplus≤exp(3w), rather than fixed α, ξ or an
assumption that the actual fraction family is sparse. -/
theorem actual_table_card {δ:ℝ} (hδ:0<δ):
    ∀ᶠ w:ℝ in atTop,∀ a b Qplus:ℝ,w^δ≤a→a≤b→
      w/(100000*(log w)^3)≤a →
      w^(-20:ℝ)/2≤(b-a)*log w → b*log w≤w →
      0≤Qplus → Qplus≤exp (3*w) →
      ∀ A:ℕ→ℤ, ((sourceTable w a Qplus (actualBin w a b) A).card:ℝ)≤w^67 := by
  filter_upwards [actual_pool_large hδ,eventually_ge_atTop (3000000:ℝ),
    tendsto_log_atTop.eventually_ge_atTop (1:ℝ)] with w hpop hwbig hv1
  intro a b Qplus hD hab hα hmin hend hQ0 hQ A
  have hw:1<w:=by linarith
  have hw0:=zero_lt_one.trans hw
  have hv:=log_pos hw
  let R:=w^a
  let z:=Z w
  let P:=actualBin w a b
  let c:=density w
  let N:=Qplus*R*z^10
  let D:=R*z^10
  let T:=sourceTable w a Qplus P A
  let L:=3000000*(log w)^2
  have hR:1<R:=by
    have ha:0<a:=(rpow_pos_of_pos hw0 _).trans_le hD
    exact one_lt_rpow hw ha
  have hR0:=zero_lt_one.trans hR
  have hRmax:R≤exp w:=by
    rw [show R=w^a by rfl,rpow_def_of_pos hw0]
    apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hab hv.le,hend]
  have hz0:0<z:=exp_pos _
  have hzmax:z≤exp w:=by
    unfold z Z
    apply exp_le_exp.mpr
    exact div_le_self hw0.le (one_le_pow₀ hv1)
  have hz10:z^10≤exp (10*w):=by
    calc
      _≤(exp w)^10:=pow_le_pow_left₀ hz0.le hzmax 10
      _=_:=by rw [←exp_nat_mul]; norm_num
  have hN0:0≤N:=by dsimp [N];positivity
  have hD0:0≤D:=by dsimp [D];positivity
  have hN:N≤exp (14*w):=by
    calc
      _≤exp (3*w)*exp w*exp (10*w):=by
        dsimp only [N]
        gcongr
      _=_:=by rw [←exp_add,←exp_add];congr 1;ring
  have hDen:D≤exp (11*w):=by
    calc
      _≤exp w*exp (10*w):=by dsimp only [D];gcongr
      _=_:=by rw [←exp_add];congr 1;ring
  have hcross:∀f∈T,∀g∈T,((cross f g).natAbs:ℝ)≤exp (26*w):=by
    intro f hf g hg
    calc
      _≤2*N*D:=table_cross_bound hN0 hD0 hf hg
      _≤2*exp (14*w)*exp (11*w):=by gcongr
      _=2*exp (25*w):=by rw [mul_assoc,←exp_add];congr 2;ring
      _≤exp w*exp (25*w):=mul_le_mul_of_nonneg_right (by
        linarith [Real.add_one_le_exp w]) (exp_pos _).le
      _=_:=by rw [←exp_add];congr 1;ring
  have hpr:∀p∈P,p.Prime∧R≤(p:ℝ):=by
    intro p hp
    obtain ⟨hp',hl,_⟩:=(actual_bin_mem hw a b p).mp hp
    exact ⟨hp',hl.le⟩
  have hlog:log R=a*log w:=log_rpow hw0 _
  have hRlarge:w≤(100000*(log w)^2)*log R:=by
    have hh: w≤a*(100000*(log w)^3):=(div_le_iff₀ (by positivity)).mp hα
    rw [hlog]
    nlinarith only [hh]
  have hover:∀f∈T,∀g∈T,f≠g→((common P A f g).card:ℝ)≤L:=by
    intro f hf g hg hne
    have h:=common_log_bound P A f g hR hpr
      ((mem_originalTable P A N D c f).mp hf).1
      ((mem_originalTable P A N D c g).mp hg).1 hne (hcross f hf g hg)
    refine h.trans ?_
    apply (div_le_iff₀ (log_pos hR)).mpr
    calc
      _≤26*((100000*(log w)^2)*log R):=mul_le_mul_of_nonneg_left hRlarge (by norm_num)
      _≤L*log R:=by dsimp only [L];nlinarith only [mul_nonneg (sq_nonneg (log w)) (log_pos hR).le]
  obtain ⟨hc,hM⟩:=selection_size (by linarith : (65537:ℝ)≤w)
  have hL:0≤L:=by dsimp [L];positivity
  have hLmax:L≤w^3:=by
    have hlw:log w≤w:=by linarith [log_le_sub_one_of_pos hw0]
    calc
      _≤3000000*w^2:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hlw 2) (by norm_num)
      _≤w*w^2:=mul_le_mul_of_nonneg_right hwbig (sq_nonneg _)
      _=_:=by ring
  have hsmall:(⌈2/c⌉₊:ℝ)^2*L<(P.card:ℝ):=by
    calc
      _≤(w^67)^2*w^3:=by
        gcongr
      _=w^137:=by ring
      _<w^300:=pow_lt_pow_right₀ hw (by norm_num)
      _≤_:=hpop a b hD hab hα hmin hend
  have hdense:∀f∈T,c*(P.card:ℝ)≤(support P A f).card:=fun f hf=>(mem_originalTable P A N D c f).mp hf |>.2.2.2
  have htable:=dense_table_card P A T hc hL hdense hover hsmall
  have hcast:(T.card:ℝ)<(⌈2/c⌉₊:ℝ):=by exact_mod_cast htable
  exact hcast.le.trans hM

end
end DotJac20261227.Eq1952ActualTable
