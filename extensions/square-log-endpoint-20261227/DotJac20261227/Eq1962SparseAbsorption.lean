import DotJac20261227.Eq1962SparsePattern

open Filter Finset
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.ErdosVarianceLargeMap OAI.Erdos970.ErdosVarianceSmallModel
open OAI.Erdos970.ErdosLargeHeightBlocks OAI.Erdos970.ErdosInversePrimeBin
open OAI.Erdos970.ErdosVarianceLargeCount
open DotJac20261227.Eq1962SparsePattern

namespace DotJac20261227.Eq1962SparseAbsorption

/-- A literal sparse squarefree sample has at most M0² residue patterns, without
pretending to use all primes below one small cutoff. -/
theorem pattern_le_modulus_sq (T0 T1 : ℕ) : patternCard T0 T1 ≤ (T0*T1)^2 := by
  unfold patternCard
  have h0 := Nat.totient_le T0
  have h1 := Nat.totient_le T1
  calc
    _ = (T0*T1)*(T0.totient*T1.totient) := by ring
    _ ≤ (T0*T1)*(T0*T1) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h0 h1)
    _ = _ := by ring

/-- Explicitly absorb K rectangles times M0² patterns. The only geometrical
input is the manuscript's ratio (1958). Start from the genuine blockCount,
not a hypothesized count bound. The prime-distribution input is not needed. -/
theorem count_budget (R theta Z : ℝ) (H T0 T1 : ℕ) (C0 : ℤ)
    (hR : 1 < R) (ht : 0 ≤ theta) (ht1 : theta ≤ 1) (hH : 0 < H) (hZ : 2 ≤ Z)
    (hheight : max (H:ℝ) (|(C0:ℝ)|/R)/(H:ℝ) ≤ Z^12)
    (hsmall : Z^13 * ((T0*T1:ℕ):ℝ)^2 ≤ R^((1:ℝ)/40)) :
    (blockCount C0 R theta H : ℝ) * (patternCard T0 T1:ℝ) * R^((9:ℝ)/10)
      ≤ R^((37:ℝ)/40) := by
  have hR0 : 0 < R := by linarith
  have hK := blockCount_source_bound C0 R theta Z H hR0 ht ht1 hH hZ hheight
  have hM : (patternCard T0 T1:ℝ) ≤ ((T0*T1:ℕ):ℝ)^2 := by
    exact_mod_cast pattern_le_modulus_sq T0 T1
  have hKM := (mul_le_mul hK hM (Nat.cast_nonneg _) (by positivity)).trans hsmall
  calc
    _ ≤ R^((1:ℝ)/40) * R^((9:ℝ)/10) :=
      mul_le_mul_of_nonneg_right hKM (Real.rpow_nonneg hR0.le _)
    _ = _ := by rw [← Real.rpow_add hR0];norm_num

/-- The log-size form is suited to §174's selected sparse support,
and does not require R ≥ z^alpha for a fixed alpha. -/
theorem small_from_log_size (R Z M w v L : ℝ)
    (hR : 1 < R) (hZ : 0 < Z) (hM : 0 < M) (hw : 0 ≤ w) (hv : 0 < v)
    (hZlog : Real.log Z ≤ w/v^5) (hMlog : Real.log M ≤ L*w/v^10)
    (hRlog : w/(100000*v^2) ≤ Real.log R)
    (hv3 : 260000000 ≤ v^3) (hv8 : 40000000*L ≤ v^8) :
    Z^13 * M^2 ≤ R^((1:ℝ)/100) := by
  apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos (by linarith) _)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,Real.log_pow, Real.log_rpow (by linarith : 0 < R)]
  norm_num
  have h1 : 13 * (w/v^5) ≤ (1/200)*(w/(100000*v^2)) := by
    calc
      _ = (13*w)/v^5 := by ring
      _ ≤ w/(20000000*v^2) := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
        nlinarith only [mul_nonneg (mul_nonneg hw (sq_nonneg v)) (sub_nonneg.mpr hv3)])
      _ = _ := by ring
  have h2 : 2 * (L*w/v^10) ≤ (1/200)*(w/(100000*v^2)) := by
    calc
      _ = (2*L*w)/v^10 := by ring
      _ ≤ w/(20000000*v^2) := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
        nlinarith only [mul_nonneg (mul_nonneg hw (sq_nonneg v)) (sub_nonneg.mpr hv8)])
      _ = _ := by ring
  linarith

/-- The single product budget from the original M0,Z implies all three
individual scales used by the actual geometry theorem, as well as the full
error budget, even for sparse and R-dependent admissible M0. -/
theorem geometry_inputs (R Z : ℝ) (H T0 T1 : ℕ) (hR : 1<R) (hZ : 2≤Z)
    (hT : 0<T0) (hT1 : 0<T1)
    (hHlo : R^((4:ℝ)/5) ≤ (H:ℝ)) (hHhi : (H:ℝ) ≤ R*Z^10)
    (hsize : Z^13*((T0*T1:ℕ):ℝ)^2 ≤ R^((1:ℝ)/100)) :
    R^((4:ℝ)/5) ≤ ((H*T0:ℕ):ℝ) ∧
    ((H*T0:ℕ):ℝ) ≤ R^((101:ℝ)/100) ∧ (T0:ℝ) ≤ R^((1:ℝ)/100) ∧
    Z^13*((T0*T1:ℕ):ℝ)^2 ≤ R^((1:ℝ)/40) := by
  have hr0 : 0<R := by linarith
  have hz1 : 1≤Z := by linarith
  have hz0 : 0≤Z := by linarith
  have ht0 : (1:ℝ) ≤ T0 := by exact_mod_cast Nat.succ_le_of_lt hT
  have ht1 : (1:ℝ) ≤ T1 := by exact_mod_cast Nat.succ_le_of_lt hT1
  have hmt : (T0:ℝ) ≤ ((T0*T1:ℕ):ℝ)^2 := by
    push_cast
    have h : (T0:ℝ) ≤ (T0:ℝ)*(T1:ℝ) := by simpa using mul_le_mul_of_nonneg_left ht1 (Nat.cast_nonneg T0 : 0≤(T0:ℝ))
    nlinarith only [sq_nonneg ((T0:ℝ)*(T1:ℝ)-1),ht0,h]
  have hz13 : 1≤Z^13 := one_le_pow₀ hz1
  have hzt : Z^10*(T0:ℝ) ≤ Z^13*((T0*T1:ℕ):ℝ)^2 := by
    apply mul_le_mul _ hmt (Nat.cast_nonneg _) (pow_nonneg hz0 _)
    exact pow_le_pow_right₀ hz1 (by decide)
  refine ⟨?_,?_,?_,?_⟩
  · push_cast
    exact hHlo.trans (by simpa using mul_le_mul_of_nonneg_left ht0 (Nat.cast_nonneg H))
  · push_cast
    calc
      _ ≤ (R*Z^10)*(T0:ℝ) := mul_le_mul_of_nonneg_right hHhi (Nat.cast_nonneg _)
      _ = R*(Z^10*(T0:ℝ)) := by ring
      _ ≤ R*R^((1:ℝ)/100) := mul_le_mul_of_nonneg_left (hzt.trans hsize) hr0.le
      _ = R^(1:ℝ)*R^((1:ℝ)/100) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hr0];norm_num
  · have hsq : ((T0*T1:ℕ):ℝ)^2 ≤ Z^13*((T0*T1:ℕ):ℝ)^2 := by
      simpa using mul_le_mul_of_nonneg_right hz13 (sq_nonneg (((T0*T1:ℕ):ℝ)))
    exact hmt.trans (hsq.trans hsize)
  · exact hsize.trans (Real.rpow_le_rpow_of_exponent_le hR.le (by norm_num))

/-- Relative error after actual division by n_p is uniformly O(w^-500),
even though the bin width goes to zero. All inputs are quantitative
geometric/population/abnormal-mode facts, not a sieve upper bound. -/
theorem normalized (C D c R w xi K M N J S : ℝ)
    (hc : 0<c) (hR : 1<R) (hw : 0<w) (hxi : 0<xi) (hC : 0≤C)
    (_hM : 0<M) (hD : 0≤D) (hN : 0<N) (hK : 0≤K) (_hJ : 0≤J) (hJM : J≤M)
    (hpop : c*(xi*R/Real.log R) ≤ N)
    (hab : J/M ≤ D/w^500)
    (hsum : S ≤ J*(C*(xi*R)/(M*Real.log R)+K*((3/2)*R^((9:ℝ)/10))))
    (hbudget : K*M*R^((9:ℝ)/10) ≤ R^((37:ℝ)/40))
    (hscale : w^500*Real.log R ≤ xi*R^((3:ℝ)/40)) :
    S/N ≤ (C*D+3/2)/(c*w^500) := by
  have hrpos : 0<R := by linarith
  have hlog := Real.log_pos hR
  have hrem : R^((37:ℝ)/40)*(w^500*Real.log R) ≤ xi*R := by
    calc
      _ ≤ R^((37:ℝ)/40)*(xi*R^((3:ℝ)/40)) :=
        mul_le_mul_of_nonneg_left hscale (Real.rpow_nonneg hrpos.le _)
      _ = xi*(R^((37:ℝ)/40)*R^((3:ℝ)/40)) := by ring
      _ = _ := by rw [← Real.rpow_add hrpos];norm_num
  let V : ℝ := xi*R/(w^500*Real.log R)
  have hV : 0≤V := by dsimp [V];positivity
  have herr : R^((37:ℝ)/40) ≤ V := (le_div_iff₀ (by positivity)).mpr hrem
  have hmain : J*(C*(xi*R)/(M*Real.log R)) ≤ (C*D)*V := by
    calc
      _ = C*(xi*R/Real.log R)*(J/M) := by ring
      _ ≤ C*(xi*R/Real.log R)*(D/w^500) := mul_le_mul_of_nonneg_left hab (by positivity)
      _ = _ := by dsimp [V];ring
  have herr2 : J*(K*((3/2)*R^((9:ℝ)/10))) ≤ (3/2)*V := by
    have hb := mul_le_mul_of_nonneg_left hJM hK
    have hb2 := (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hrpos.le ((9:ℝ)/10))).trans
      (hbudget.trans herr)
    nlinarith only [hb2]
  have hS : S ≤ (C*D+3/2)*V := by nlinarith only [hsum,hmain,herr2]
  have hNV : c*w^500*V ≤ N := by
    have he : c*w^500*V = c*(xi*R/Real.log R) := by
      dsimp [V]
      field_simp
    exact he.trans_le hpop
  apply (div_le_div_iff₀ hN (by positivity)).mpr
  have ha := mul_le_mul_of_nonneg_right hS (by positivity : 0 ≤ c*w^500)
  have hb := mul_le_mul_of_nonneg_left hNV (by positivity : 0 ≤ C*D+3/2)
  nlinarith only [ha,hb]

/-- For the manuscript's shrinking bin one needs a genuinely uniform estimate;
fixed-xi, fixed-epsilon domination does not give it. Here all polynomial
losses are absorbed once log(R) ≥ exp(v)/(10^5 v²). -/
theorem eventual_shrinking_scale : ∀ᶠ v : ℝ in atTop,
    ∀ R xi : ℝ, 1 < R → Real.exp v/(100000*v^2) ≤ Real.log R →
      1/(4*(Real.exp v)^20) ≤ xi →
      (Real.exp v)^500 * Real.log R ≤ xi*R^((3:ℝ)/40) := by
  have hexp : ∀ᶠ v : ℝ in atTop, (1042000000:ℝ)*v^3 ≤ Real.exp v := by
    have h := (Real.isLittleO_pow_exp_atTop (n:=3)).bound (by norm_num : (0:ℝ) < 1/1042000000)
    filter_upwards [h,eventually_gt_atTop (0:ℝ)] with v hv hp
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (Real.exp_pos _).le] at hv
    linarith
  have hlog := (isLittleO_log_rpow_rpow_atTop (1:ℝ) (by norm_num : (0:ℝ)<1/40)).bound zero_lt_one
  obtain ⟨B,hB⟩ := eventually_atTop.mp hlog
  filter_upwards [hexp,eventually_ge_atTop (max 2 (max B (Real.log 4)))] with v he hv
  intro R xi hR hscale hxi
  have hv2 : 2 ≤ v := (le_max_left _ _).trans hv
  have hvB : B ≤ v := (le_max_left _ _).trans ((le_max_right _ _).trans hv)
  have hv4 : Real.log 4 ≤ v := (le_max_right _ _).trans ((le_max_right _ _).trans hv)
  have hv0 : 0 < v := by linarith
  have hR0 : 0 < R := by linarith
  have hlogR := Real.log_pos hR
  have hj : 10420*v ≤ Real.log R := by
    have hle : 10420*v ≤ Real.exp v/(100000*v^2) :=
      (le_div_iff₀ (by positivity)).mpr (by nlinarith only [he])
    exact hle.trans hscale
  have hrB : B ≤ R := hvB.trans (by linarith [Real.log_le_sub_one_of_pos hR0])
  have hlogr : Real.log R ≤ R^((1:ℝ)/40) := by
    simpa only [Real.rpow_one,Real.norm_eq_abs, abs_of_nonneg hlogR.le,
      abs_of_nonneg (Real.rpow_nonneg hR0.le _),one_mul] using hB R hrB
  have hpower : 4*(Real.exp v)^520 ≤ R^((1:ℝ)/20) := by
    apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hR0 _)).mp
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_exp,Real.log_rpow hR0]
    norm_num
    linarith
  have hmul := mul_le_mul hpower hlogr hlogR.le (Real.rpow_nonneg hR0.le _)
  rw [← Real.rpow_add hR0,show (1:ℝ)/20+1/40=3/40 by norm_num] at hmul
  have hbase : (Real.exp v)^500 * Real.log R ≤ (1/(4*(Real.exp v)^20))*R^((3:ℝ)/40) := by
    rw [one_div, ← div_eq_inv_mul]
    apply (le_div_iff₀ (by positivity)).mpr
    convert hmul using 1
    ring
  exact hbase.trans (mul_le_mul_of_nonneg_right hxi (Real.rpow_nonneg hR0.le _))

#print axioms eventual_shrinking_scale


/-- Complete conditional §176.5 transfer, with the true prime numerator and denominator:
for EVERY qualifying subset of actual patterns, the only external estimates are the
manuscript input (1949) for prime-bin population, log/height budgets, and the
independent abnormal-pattern proportion (Lemma 232). Neither the rectangular sieve nor
its outer summation/normalization is a hypothesis. -/
theorem sparse_transfer (L D c : ℝ) (hD : 0≤D) (hc : 0<c) :
    ∃ B R0 : ℝ, 0 < B ∧ 1 < R0 ∧ ∀ᶠ v : ℝ in atTop,
      ∀ R xi Z : ℝ, R0 ≤ R → 0<xi → xi≤1 →
      Real.exp v/(100000*v^2) ≤ Real.log R → 1/(4*(Real.exp v)^20) ≤ xi →
      2≤Z → Real.log Z ≤ Real.exp v/v^5 →
      ∀ H T0 T1 : ℕ, 2≤H → 0<T0 → 0<T1 → Squarefree T0 →
      (∀ t : ℕ,t.Prime → t∣T0 → t∣H) → T1.Coprime (H*T0) →
      R^((4:ℝ)/5) ≤ (H:ℝ) → (H:ℝ) ≤ R*Z^10 →
      Real.log ((T0*T1:ℕ):ℝ) ≤ L*Real.exp v/v^10 →
      ∀ C0 : ℤ, Int.gcd C0 (H:ℤ)=1 → max (H:ℝ) (|(C0:ℝ)|/R)/(H:ℝ)≤Z^12 →
      ∀ (hP : ∀ p ∈ primeBin R xi, p.Prime) (F : Finset Pattern), F ⊆ allPatterns T0 T1 →
      (F.card:ℝ)/(patternCard T0 T1:ℝ) ≤ D/(Real.exp v)^500 →
      c*(xi*R/Real.log R) ≤ ((primeBin R xi).card:ℝ) →
      ((event R xi H T0 T1 C0 hP F).card:ℝ)/((primeBin R xi).card:ℝ)
        ≤ B/(Real.exp v)^500 := by
  classical
  obtain ⟨C,R0,hC,hR0,hbound⟩ := eq1962_source_event
  refine ⟨(C*D+3/2)/c,R0,by positivity,hR0,?_⟩
  filter_upwards [eventual_shrinking_scale,eventually_gt_atTop (0:ℝ),
    (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).eventually_ge_atTop (260000000:ℝ),
    (tendsto_pow_atTop (by decide : (8:ℕ) ≠ 0)).eventually_ge_atTop (40000000*L)] with v hv hv0 hv3 hv8
  intro R xi Z hR hxi hxi1 hlog hhxi hZ hzlog H T0 T1 hH hT hT1 hsf hs hcop hHlo hHhi hm
    C0 hC0 hheight hP F hF hab hpop
  have hR1 := hR0.trans_le hR
  have hTreal : 0<((T0*T1:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hT hT1
  have hm' := small_from_log_size R Z ((T0*T1:ℕ):ℝ) (Real.exp v) v L hR1 (by linarith)
    hTreal (Real.exp_pos _).le hv0 hzlog hm hlog hv3 hv8
  obtain ⟨hNl,hNh,hTb,hkm⟩ := geometry_inputs R Z H T0 T1 hR1 hZ hT hT1 hHlo hHhi hm'
  have hbudget := count_budget R xi Z H T0 T1 C0 hR1 hxi.le hxi1 (by omega) hZ hheight hkm
  have hb := hbound R hR xi hxi hxi1 H T0 T1 hH hT hT1 hsf hs hcop hNl hNh hTb
    C0 hC0 hP F (fun u hu => allPatterns_units _ _ (hF hu))
  have hN : 0<((primeBin R xi).card:ℝ) :=
    (mul_pos hc (div_pos (mul_pos hxi (by linarith)) (Real.log_pos hR1))).trans_le hpop
  have hJM : (F.card:ℝ) ≤ (patternCard T0 T1:ℝ) := by
    exact_mod_cast ((Finset.card_le_card hF).trans_eq (allPatterns_card T0 T1))
  have hM : 0<(patternCard T0 T1:ℝ) := by exact_mod_cast patternCard_pos T0 T1 hT hT1
  have hn := normalized C D c R (Real.exp v) xi (blockCount C0 R xi H)
    (patternCard T0 T1) (primeBin R xi).card F.card (event R xi H T0 T1 C0 hP F).card
    hc hR1 (Real.exp_pos _) hxi hC.le hM hD hN (Nat.cast_nonneg _) (Nat.cast_nonneg _) hJM
    hpop hab hb hbudget (hv R xi hR1 hlog hhxi)
  simpa only [div_div] using hn

#print axioms sparse_transfer
#print axioms count_budget
#print axioms small_from_log_size
#print axioms normalized
end DotJac20261227.Eq1962SparseAbsorption