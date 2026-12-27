import DotJac20261227.Eq1946SmallPrimeClosure
import DotJac20261227.Eq1946SmallMovingScales
import DotJac20261227.DayMovingPopulationTransfer
import DotJac20261227.Eq232LogModulus

/-! Actual small-height joint-event corollary on the real moving prime bin.
Both weighted W and H tests are evaluated on literal residue labels of
b+q(k+pj); no assumption of prime independence or arbitrary probability
is needed. Geometric and selected-plan source hypotheses remain explicit. -/
namespace DotJac20261227.Eq1946SmallPrimeBad
open Finset Filter
open OAI.Erdos970.ErdosInversePrimeBin OAI.Erdos970.ErdosVarianceSmallModel
open DotJac20261227.Eq1946SmallClassApproxDraft DotJac20261227.Eq1946SmallPrimeBridgeDraft
open DotJac20261227.Eq1946SmallPrimeDominationDraft DotJac20261227.Eq1946SmallSourceMeasureGlueDraft
open DotJac20261227.Eq1946SmallLiteralSource DotJac20261227.Eq1946SmallPrimeClosure
open DotJac20261227.Eq1946SmallMovingScales DotJac20261227.Eq1962SparsePrimeBin
open DotJac20261227.Eq1946ApproxSource DotJac20261227.Eq1946ActualRelative
open DotJac20261227.Eq1946HighSource DotJac20261227.Eq1946WeightedUnion
open DotJac20261227.Eq1946RelativeMoments DotJac20261227.Eq1939SourceVariance
open DotJac20261227.Eq232IndependentDensity DotJac20261227.Eq232ActualH
open DotJac20261227.Eq1944Integrated DotJac20261227.Eq232FiniteTests
open scoped BigOperators Classical Topology
noncomputable section
universe uI uB uT uK
set_option maxHeartbeats 8000000

/-- In the true small-height case no prime from the actual bin is lost
by the old goodPrimes restriction p∤H. -/
theorem all_good_small_height (P : Finset ℕ) (H : ℕ) (R : ℝ)
    (hR : 1<R) (hH : 0<H) (hHsmall : (H:ℝ) ≤ R^((4:ℝ)/5))
    (hP : ∀p∈P,p.Prime ∧ R<(p:ℝ)) : goodPrimes P H=P := by
  classical
  ext p
  unfold goodPrimes
  rw [mem_filter]
  constructor
  · exact And.left
  · intro hp
    obtain ⟨hpp,hpr⟩ := hP p hp
    have hpow : R^((4:ℝ)/5) ≤ R := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR.le (show (4:ℝ)/5 ≤ 1 by norm_num)
    have hlt : H<p := by exact_mod_cast (hHsmall.trans_lt (hpow.trans_lt hpr))
    refine ⟨hp,(hpp.coprime_iff_not_dvd.mpr (fun hd=>hlt.not_ge (Nat.le_of_dvd hH hd))).symm⟩

/-- The floor and truncation indices can genuinely be chosen at every
large v, without an additional existence assumption. -/
theorem source_natural_choices (v : ℝ) (hv : 2 ≤ v) (A : Finset ℕ)
    (hA : ∀t∈A,(t:ℝ) ≤ Real.exp v) : ∃ N k : ℕ, 0<N ∧ (∀t∈A,t ≤ N) ∧
        (N:ℝ) ≤ Real.exp v ∧ v^2 ≤ k ∧ ((2*k+1:ℕ):ℝ) ≤ 4*v^2 := by
  let N := ⌊Real.exp v⌋₊
  let k := ⌈v^2⌉₊
  have hExp : 1 ≤ Real.exp v := Real.one_le_exp (by linarith)
  have hN : 1 ≤ N := (Nat.le_floor_iff (by positivity : 0 ≤ Real.exp v)).mpr (by simpa using hExp)
  have hNv := Nat.floor_le (show 0 ≤ Real.exp v by positivity)
  have hk : v^2 ≤ (k:ℝ) := Nat.le_ceil _
  have hku : (k:ℝ)<v^2+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨N,k,by omega,fun t ht=>(Nat.le_floor_iff (by positivity : 0 ≤ Real.exp v)).mpr (hA t ht),hNv,hk,?_⟩
  push_cast
  nlinarith only [hku,hv,sq_nonneg (v-2)]
/-- The product for the new genuine finite source is precisely the old
selected-plan product in (1932), since both are the same distinct set
of small and selected large primes. -/
theorem selected_product_eq {I : Type*} [Fintype I] (A : Finset ℕ) (q : I → ℕ) (H : ℕ)
    (hq : Function.Injective q) (hc : Disjoint A (univ.image q)) :
    selectedT0 A q H*selectedT1 A q H =
      Eq1962ActualSplit.sourceT0 A q H*Eq1962ActualSplit.sourceT1 A q H := by
  classical
  rw [Eq1962ActualSplit.source_product]
  unfold selectedT0 selectedT1 part0 part1
  rw [Finset.prod_filter_mul_prod_filter_not, testPrimes, Finset.prod_union hc,
      Eq1962ActualResidues.T0_eq]
  unfold Eq1962ActualResidues.T1
  congr 1
  rw [Finset.prod_image]
  intro i _ j _ he
  exact hq he

/-- Actual (1932) supplies the logarithmic tested-product input with
absolute constant 55, also for this new divisibility split. -/
theorem selected_log_budget {I : Type*} [Fintype I] {m G : ℕ} (v : ℝ) (hv : 6 ≤ v)
    (hm : (m:ℝ) ≤ 8*v+1) (hG : (G:ℝ) ≤ v+4)
    (A : Finset ℕ) (hA : ∀t∈A,t.Prime ∧ (t:ℝ) ≤ Real.exp v/v^12)
    (q : I → ℕ) (hq : ∀p,0<q p) (hqinj : Function.Injective q) (hc : Disjoint A (univ.image q))
    (τ : I → ℝ) (hτ : ∀p,0 ≤ τ p) (Dc : Fin m → Finset I) (g : I → Fin G)
    (hcover : ∀p,∃i,p∈Dc i) (hRate : ∀p,Real.log (q p:ℝ)=(Real.exp v/v^12)*τ p)
    (hgood : ∀i j,∑p∈(Dc i).filter (fun p=>g p=j),τ p ≤ 3) (H : ℕ) :
    Real.log ((selectedT0 A q H*selectedT1 A q H:ℕ):ℝ) ≤ 55*Real.exp v/v^10 := by
  rw [selected_product_eq A q H hqinj hc]
  exact Eq232LogModulus.actual_modulus_bound v hv hm hG A hA q hq τ hτ Dc g hcover hRate hgood H
/-- Convert a true bad-prime cardinality estimate to the same harmonic
prime mass on the shrinking bin. No uniformity of prime reciprocals
inside the bin is assumed; the factor 1+ξ is explicit. -/
theorem harmonic_bad_from_ratio (P S : Finset ℕ) (hs : S⊆P) (R ξ ε : ℝ)
    (hR : 0<R) (hξ : 0 ≤ ξ) (hε : 0 ≤ ε)
    (hbin : ∀p∈P,R<(p:ℝ) ∧ (p:ℝ) ≤ (1+ξ)*R)
    (hCount : (S.card:ℝ)/(P.card:ℝ) ≤ ε) :
    (∑p∈S,1/(p:ℝ)) ≤ (1+ξ)*ε*(∑p∈P,1/(p:ℝ)) := by
  classical
  by_cases hp : P.Nonempty
  · have hpc : 0<(P.card:ℝ) := by exact_mod_cast card_pos.mpr hp
    have hcard := (div_le_iff₀ hpc).mp hCount
    have hR' : 0<(1+ξ)*R := by positivity
    have hlow : (P.card:ℝ)/((1+ξ)*R) ≤ ∑p∈P,1/(p:ℝ) := by
      calc
        _ = ∑_p∈P,1/((1+ξ)*R) := by simp [div_eq_mul_inv]
        _ ≤ _ := sum_le_sum (fun p hp=>one_div_le_one_div_of_le (hR.trans (hbin p hp).1) (hbin p hp).2)
    calc
      _ ≤ ∑_p∈S,1/R := sum_le_sum (fun p hp=>one_div_le_one_div_of_le hR (hbin p (hs hp)).1.le)
      _ = (S.card:ℝ)/R := by simp [div_eq_mul_inv]
      _ ≤ ε*(P.card:ℝ)/R := div_le_div_of_nonneg_right hcard hR.le
      _ = (1+ξ)*ε*((P.card:ℝ)/((1+ξ)*R)) := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)
  · have hPe : P=∅ := not_nonempty_iff_eq_empty.mp hp
    have hSe : S=∅ := by simpa [hPe] using hs
    simp [hPe,hSe]
/-- Width η is the genuine equal-log-grid width exp θ−1, not silently
replaced by the full ξ=w⁻²⁰ bin. Even the lower width ξ/3 suffices for
both the integer envelope and the true prime denominator. -/
theorem moving_width_log (v η : ℝ) (hv : 0 ≤ v) (hη : xi v/3 ≤ η) :
    0<η ∧ -20*v-2 ≤ Real.log η := by
  have hx := (xi_bounds v hv).1
  have hηp := (show 0<xi v/3 by positivity).trans_le hη
  have hh := Real.log_le_log (show 0<xi v/3 by positivity) hη
  rw [Real.log_div hx.ne' (by norm_num : (3:ℝ)≠0),xi_log] at hh
  have h3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)]
  exact ⟨hηp,by linarith only [hh,h3]⟩

theorem actual_integer_model_width (v D R η : ℝ) (H : ℕ) (C0 : ℤ)
    (hv : 100 ≤ v) (hD : 1 ≤ D) (hR : 0<R) (hH : 0<H)
    (hη : xi v/3 ≤ η) (hη1 : η ≤ 1)
    (hTlog : D*v^5 ≤ Real.log (totalScale R (H:ℝ) (C0:ℝ))) :
    2 ≤ modelLength R η (H:ℝ) (C0:ℝ) ∧
    0<envelopeSize R η H C0 ∧ D*v^5-21*v ≤ Real.log (envelopeSize R η H C0) ∧
    Real.log H ≤ Real.log (envelopeSize R η H C0)+v := by
  let Y := modelLength R η (H:ℝ) (C0:ℝ)
  let T := totalScale R (H:ℝ) (C0:ℝ)
  let J := envelopeSize R η H C0
  have hHr : 0<(H:ℝ) := by exact_mod_cast hH
  obtain ⟨hηp,hηlog⟩ := moving_width_log v η (by linarith) hη
  have hYL := modelLength_bounds R η (H:ℝ) (C0:ℝ) hR hηp.le hη1 hHr
  have hYp : 0<Y := hHr.trans_le hYL.1
  have hTp : 0<T := hHr.trans_le (le_max_left _ _)
  have hlog := Real.log_le_log (mul_pos hηp hTp) hYL.2
  rw [Real.log_mul hηp.ne' hTp.ne'] at hlog
  have hLow : D*v^5-20*v-2 ≤ Real.log Y := by linarith only [hTlog,hlog,hηlog]
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hv4 : 100^4 ≤ v^4 := pow_le_pow_left₀ (by norm_num) hv 4
  have hpow : 100^4*v ≤ v^5 := by
    have hh := mul_le_mul_of_nonneg_right hv4 (show 0 ≤ v by linarith)
    rw [show v^4*v=v^5 by ring] at hh
    exact hh
  have hDv : v^5 ≤ D*v^5 := le_mul_of_one_le_left (by positivity) hD
  have hY2 : 2 ≤ Y := (Real.log_le_log_iff (by norm_num) hYp).mp (by
    nlinarith only [hLow,hlog2,hpow,hDv,hv])
  have hArea := integer_area R η H C0 hR hηp hH hY2
  have hJlog := Real.log_le_log (show 0<Y/2 by positivity) hArea.2.1
  rw [Real.log_div hYp.ne' (by norm_num : (2:ℝ)≠0)] at hJlog
  have hHlog := Real.log_le_log hHr hYL.1
  exact ⟨hY2,hArea.1,by linarith only [hLow,hJlog,hlog2,hv],by linarith only [hHlog,hJlog,hlog2,hv]⟩

theorem actual_small_scales_width (L : ℝ) (hL : 0 ≤ L) :
    ∀ᶠ v : ℝ in atTop, ∀ (R D η : ℝ) (H M0 : ℕ) (C0 : ℤ),
      1<R → 1 ≤ D → xi v/3 ≤ η → η ≤ 1 → 0<H → 0<M0 → Real.exp v/(10^5*v^2) ≤ Real.log R → Real.log (M0:ℝ) ≤ L*Real.exp v/v^10 → totalScale R (H:ℝ) (C0:ℝ)/(H:ℝ) ≤ (Eq1946SmallMovingScales.Z v)^12 → D*v^5 ≤ Real.log (totalScale R (H:ℝ) (C0:ℝ)) → (M0:ℝ) ≤ R^((1:ℝ)/20) ∧ R^((19:ℝ)/20) ≤ primeWidth R η (H:ℝ) (C0:ℝ) ∧
      2 ≤ modelLength R η (H:ℝ) (C0:ℝ) ∧ 0<envelopeSize R η H C0 ∧
      D*v^5-21*v ≤ Real.log (envelopeSize R η H C0) ∧ Real.log H ≤ Real.log (envelopeSize R η H C0)+v := by
  have hE : ∀ᶠ v : ℝ in atTop,21*v^6 ≤ Real.exp v := by
    have h := (Real.isLittleO_pow_exp_atTop (n:=6)).bound (by norm_num : (0:ℝ)<1/21)
    filter_upwards [h,eventually_ge_atTop (0:ℝ)] with v hv hp
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (Real.exp_pos _).le] at hv
    linarith
  filter_upwards [hE,eventually_ge_atTop (max 26000000 (max 100 (2000000*L)))] with v he hv
  intro R D η H M0 C0 hR hD hη hη1 hH hM hRlog hMlog hratio hTlog
  have hv100 : 100 ≤ v := (le_max_left _ _).trans ((le_max_right _ _).trans hv)
  have hv1 : 1 ≤ v := by linarith
  have hvp : 0<v := by linarith
  have hp8 : 2000000*L ≤ v^8 := ((le_max_right _ _).trans ((le_max_right _ _).trans hv)).trans (le_self_pow₀ hv1 (by norm_num))
  have hp3 : 26000000 ≤ v^3 := ((le_max_left _ _).trans hv).trans (le_self_pow₀ hv1 (by norm_num))
  obtain ⟨hηp,hηlog⟩ := moving_width_log v η hvp.le hη
  have hZpos : 0<Eq1946SmallMovingScales.Z v := by unfold Eq1946SmallMovingScales.Z; positivity
  have hInv : 1/Eq1946SmallMovingScales.Z v ≤ η := by
    apply (Real.log_le_log_iff (by positivity) hηp).mp
    rw [Real.log_div (by norm_num) hZpos.ne',Real.log_one,Eq1946SmallMovingScales.Z,Real.log_exp]
    have hh : 21*v ≤ Real.exp v/v^5 := (le_div_iff₀ (by positivity)).mpr (by convert he using 1; ring)
    linarith only [hh,hηlog,hv100]
  have hMbound := actual_modulus_bound v R L M0 hvp hR hM hL hMlog hRlog hp8
  have hZLog := actual_logZ_bound (Real.exp v) v R (Eq1946SmallMovingScales.Z v) (Real.exp_pos _) hvp
    (by unfold Eq1946SmallMovingScales.Z; rw [Real.log_exp]) hRlog hp3
  have hWidth := width_lower_from_log R η (H:ℝ) (C0:ℝ) (Eq1946SmallMovingScales.Z v) hR hηp hη1
    (by exact_mod_cast hH) hZpos hInv hratio hZLog
  exact ⟨hMbound,hWidth,actual_integer_model_width v D R η H C0 hv100 hD (by linarith) hH hη hη1 hTlog⟩
/-- Uniform true small-H bad fraction, including both classes of tested
statistics and the joint selected variable-size population. The finite
hypotheses are precisely source scale/qualification and original
integer identities, not (1946) or (1960). The bin is (R,(1+ξ)R]. -/
theorem actual_small_bad_all (L b0 cBudget : ℝ) (hL : 0 ≤ L) (hb0 : 0<b0) (hcBudget : 1 ≤ cBudget) :
    ∃ R0 : ℝ, 2 ≤ R0 ∧ ∀ᶠ v : ℝ in atTop,
    ∀ (I : Type uI) [Fintype I] [LinearOrder I] (B : Type uB) [DecidableEq B]
      (T : Type uT) [DecidableEq T] (Ktype : Type uK) [DecidableEq Ktype],
    ∀ (G J : ℕ) (A : Finset ℕ) (hA : ∀t∈A,t.Prime ∧ (t:ℝ) ≤ Real.exp v),
      (G:ℝ) ≤ v+4 → 0 < mass J A → (J:ℝ) ≤ mass J A*Real.exp v/2 → ∀ (q : I → ℕ) (hqP : ∀i,(q i).Prime),
      Function.Injective q → Disjoint A (univ.image q) → ∀ (Δ : I → ℝ), (∀p,1 ≤ Δ p) → (∀p,Δ p/(q p:ℝ) ≤ Real.exp (-b0*v)) → ∀ (bs : Finset B) (ts : Finset T) (bands : Finset Ktype)
      (Dcol : B → Columns (P:=I) G) (Ytest : T → HTest (P:=I) G) (band : T → Ktype) (index : Ktype → ℕ),
      (∀i∈bs,qualified (Dcol i) v q Δ ∧ Wgeometry (Dcol i) v J q Δ) → (∀j∈ts,qualified (Ytest j).D v q Δ ∧ Hgeometry (Ytest j) v b0 J q Δ) → (∀j∈ts,band j∈bands) → (bs.card:ℝ) ≤ (Real.exp v)^2 → (bands.card:ℝ) ≤ (Real.exp v)^2 → (∀l∈bands,((ts.filter (band ·=l)).card:ℝ) ≤ (Real.exp v)^(2*(index l+1))) → (∀j∈ts,1000*(index (band j)+1) ≤ (Ytest j).order) → ∀ (Ntest : ℕ), (∀i∈bs,2*(Dcol i).depth ≤ Ntest) → (∀j∈ts,(Ytest j).order*(Ytest j).D.depth ≤ Ntest) → (Ntest:ℝ) ≤ cBudget*v^2 → ∀ (R D η : ℝ) (H qProd qA qE Ds : ℕ) (C0 As b : ℤ) (a : ℕ → ℤ)
      (hP : ∀p∈primeBin R η,p.Prime),
      R0 ≤ R → 1 ≤ D → xi v/3 ≤ η → η ≤ 1 → 0<H → Int.gcd C0 (H:ℤ)=1 → qProd=qA*qE → H=Ds*qE → C0*(qA:ℤ)=(Ds:ℤ)*b-As → (∀t∈testPrimes A q,qProd.Coprime t) → (∀t∈testPrimes A q,(t:ℝ) ≤ R) → (H:ℝ) ≤ R^((4:ℝ)/5) → Real.exp v/(10^5*v^2) ≤ Real.log R → Real.log ((selectedT0 A q H*selectedT1 A q H:ℕ):ℝ) ≤ L*Real.exp v/v^10 → totalScale R (H:ℝ) (C0:ℝ)/(H:ℝ) ≤ (Eq1946SmallMovingScales.Z v)^12 → D*v^5 ≤ Real.log (totalScale R (H:ℝ) (C0:ℝ)) → (∀ i,Real.log (q i:ℝ) ≤ D*v) → ∀ (N k : ℕ), 0<N → (∀t∈A,t ≤ N) → (N:ℝ) ≤ Real.exp v → v^2 ≤ k → ((2*k+1:ℕ):ℝ) ≤ 4*v^2 → (((univ : Finset (goodPrimes (primeBin R η) H)).filter
        (fun p=>literalDecoder A (fun t ht=>(hA t ht).1) q hqP p.val qProd
          (primeK (primeBin R η) H C0 hP p) b a ∈
          actualBad bs ts Dcol Ytest J A q Δ (Real.exp v))).card:ℝ)/
          ((primeBin R η).card:ℝ) ≤ 128*btConstant/(Real.exp v)^500 := by
  obtain ⟨R1,hR1,hbin⟩ := prime_bin_lower
  let R0 := max R1 (btThreshold^10)
  refine ⟨R0,hR1.trans (le_max_left _ _),?_⟩
  filter_upwards [hbin, actual_small_scales_width L hL, actual_approx_bad_all.{uI,uB,uT,uK} b0 hb0,
    eventually_ge_atTop (10000*(cBudget+1))] with v hbin hscales hbad hv
  intro I _ _ B _ T _ Ktype _ G J A hA hG hMass hJ q hqP hqinj hcross Δ hΔ hratio
    bs ts bands Dcol Ytest band index hDcol hYtest hmap hbs hbds htcount horder
    Ntest hW hHtest hNtest R D η H qProd qA qE Ds C0 As b a hP hR0 hD hη hxle hH hC0
    hq hHT hC hqtest hInner hHsmall hRlog hModlog hGeometric hTlog hqlog
    N k hN hAN hNv hklo hkhi
  classical
  let P := primeBin R η
  let hAp : ∀t∈A,t.Prime := fun t ht=>(hA t ht).1
  let np := (P.card:ℝ)
  have hv0 : 0 ≤ v := by nlinarith
  have hxpos : 0<η := (moving_width_log v η hv0 hη).1
  have hR2 : 2 ≤ R := hR1.trans ((le_max_left _ _).trans hR0)
  have hR : 1<R := by linarith
  have hRpos : 0<R := by linarith
  have hpBin : ∀p∈P,R<(p:ℝ) ∧ (p:ℝ) ≤ (1+η)*R := by
    intro p hp
    have hh := (mem_primeBin hRpos.le hxpos.le p).mp hp
    tauto
  have hOuter : ∀p∈P,∀t∈testPrimes A q,t<p := by
    intro p hp t ht
    have hh := (hInner t ht).trans_lt (hpBin p hp).1
    exact_mod_cast hh
  have hxinv : 1/(4*(Real.exp v)^20) ≤ η := by
    apply le_trans _ hη
    unfold xi
    rw [div_div]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    linarith only [show 0<(Real.exp v)^20 by positivity]
  have hRlog' : Real.exp v/(100000*v^2) ≤ Real.log R := by norm_num at hRlog ⊢; exact hRlog
  have hpLow := hbin R η ((le_max_left _ _).trans hR0) hxpos hxle hRlog' hxinv
  have hNplow : (1/4:ℝ)*η*R/Real.log R ≤ np := by
    dsimp [np,P]
    convert hpLow using 1; ring
  have hlogR : 0<Real.log R := Real.log_pos hR
  have hnp : 0<np := (show 0<(1/4:ℝ)*η*R/Real.log R by positivity).trans_le hNplow
  obtain ⟨hT0,hT1,_,_⟩ := selected_moduli_pos A q hAp hqP H
  let M0 := selectedT0 A q H*selectedT1 A q H
  have hM0 : 0<M0 := Nat.mul_pos hT0 hT1
  obtain ⟨hMod,hX,hY,hJm,hJscale,hHscale⟩ := hscales R D η H M0 C0 hR hD hη hxle hH hM0 hRlog hModlog hGeometric hTlog
  have hMod' : (selectedT0 A q H:ℝ)*(selectedT1 A q H:ℝ) ≤ R^((1:ℝ)/20) := by simpa only [M0,Nat.cast_mul] using hMod
  have hBT : btThreshold ≤ R^((1:ℝ)/10) := by
    have ht : 0<btThreshold := by linarith [btSpecification.2.1]
    apply (Real.log_le_log_iff ht (Real.rpow_pos_of_pos hRpos _)).mp
    rw [Real.log_rpow hRpos]
    have hPow : btThreshold^10 ≤ R := (le_max_right _ _).trans hR0
    have hh := Real.log_le_log (pow_pos ht _) hPow
    rw [Real.log_pow] at hh
    norm_num at hh
    linarith
  have hHscale' : Real.log H ≤ Real.log (envelopeSize R η H C0)+cBudget*v :=
    hHscale.trans (add_le_add le_rfl (le_mul_of_one_le_left hv0 hcBudget))
  obtain ⟨ν,hν,hclass,hdom⟩ := literal_actual_source A hAp q hqP hqinj hcross P R η H qProd qA qE Ds C0 As b a
    hP hR hxpos hxle hH hC0 hpBin hq hHT hC hqtest hOuter hHsmall hMod' hX hBT hY np (1/4) hnp (by norm_num) hNplow
    J N hN hAN v D cBudget hD (by linarith) hv hNv k hklo hkhi hJscale hHscale' Ntest hNtest hqlog
  have hpc : ∀p r : I,p≠r → (q p).Coprime (q r) := by
    intro p r hpr
    exact (Nat.coprime_primes (hqP p) (hqP r)).mpr (fun he=>hpr (hqinj he))
  have hAc : ∀t∈A,∀p : I,t.Coprime (q p) := by
    intro t ht p
    apply (Nat.coprime_primes (hAp t ht) (hqP p)).mpr
    intro he
    have hh := Finset.disjoint_left.mp hcross ht
    apply hh
    rw [he]
    exact mem_image_of_mem q (mem_univ p)
  have hbad' := hbad I B T Ktype G J A hG hA hMass hJ q (fun i=>(hqP i).pos) hpc hAc Δ hΔ hratio
    bs ts bands Dcol Ytest band index hDcol hYtest hmap hbs hbds htcount horder ν Ntest (fun ω _=>hν ω) hW hHtest hclass
  have hd := hdom (fun ω=>ω∈actualBad bs ts Dcol Ytest J A q Δ (Real.exp v))
  have hα : 0 ≤ 4*btConstant/(1/4:ℝ) := div_nonneg (mul_nonneg (by norm_num) btSpecification.1.le) (by norm_num)
  have hh := hd.trans (mul_le_mul_of_nonneg_left hbad' hα)
  have he : 4*btConstant/(1/4:ℝ)*(8/(Real.exp v)^500)=128*btConstant/(Real.exp v)^500 := by ring
  have hfinal := hh.trans_eq he
  convert hfinal using 1
  unfold np P
  apply congrArg (fun n:ℕ=>(n:ℝ)/((primeBin R η).card:ℝ))
  apply congrArg Finset.card
  ext p
  simp

end
end DotJac20261227.Eq1946SmallPrimeBad
