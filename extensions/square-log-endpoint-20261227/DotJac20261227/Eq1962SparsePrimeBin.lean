import DotJac20261227.Eq1962SparseAbsorption
import DotJac20261227.PrimeNearFull177

open Filter Finset
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.ErdosVarianceLargeMap OAI.Erdos970.ErdosVarianceSmallModel
open OAI.Erdos970.ErdosInversePrimeBin OAI.Erdos970.ErdosVarianceLargeCount
open DotJac20261227.Eq1962SparsePattern DotJac20261227.Eq1962SparseAbsorption
open DotJac20261227.PrimeNearFull177

namespace DotJac20261227.Eq1962SparsePrimeBin

theorem bin_eq_actual (R xi : ℝ) (hR : 0<R) (hxi : 0≤xi) :
    primeBin R xi = primePopulation ((1+xi)*R) (xi*R) := by
  ext p
  rw [mem_primeBin hR.le hxi]
  unfold primePopulation
  rw [mem_filter,mem_range,Nat.lt_succ_iff, Nat.le_floor_iff (by positivity : 0≤(1+xi)*R)]
  rw [show (1+xi)*R-xi*R=R by ring]
  tauto

/-- Uniform (1949) lower bound for the manuscript's own changing-p sample, on
the entire shrinking-bin scale, without treating its cardinality as an input. -/
theorem prime_bin_lower : ∃ R0 : ℝ, 2≤R0 ∧ ∀ᶠ v : ℝ in atTop,
    ∀ R xi : ℝ, R0≤R → 0<xi → xi≤1 →
      Real.exp v/(100000*v^2) ≤ Real.log R → 1/(4*(Real.exp v)^20) ≤ xi →
      (1/4)*(xi*R/Real.log R) ≤ ((primeBin R xi).card:ℝ) := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (near_full_prime_count (1/2) (by norm_num))
  refine ⟨max 2 B,le_max_left _ _,?_⟩
  have he : ∀ᶠ v : ℝ in atTop, (1042000000:ℝ)*v^3 ≤ Real.exp v := by
    have h := (Real.isLittleO_pow_exp_atTop (n:=3)).bound (by norm_num : (0:ℝ) < 1/1042000000)
    filter_upwards [h,eventually_gt_atTop (0:ℝ)] with v hv hp
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (Real.exp_pos _).le] at hv
    linarith
  filter_upwards [he,eventually_ge_atTop (max 2 (Real.log 8))] with v hexp hv
  intro R xi hR hxi hxi1 hRlog hxil
  have h2 : 2≤R := (le_max_left _ _).trans hR
  have hr0 : 0<R := by linarith
  have hlog := Real.log_pos (by linarith : 1<R)
  have hv0 : 0<v := by linarith [le_max_left (2:ℝ) (Real.log 8)]
  have h8 : Real.log 8≤v := (le_max_right _ _).trans hv
  have hj : 10420*v ≤ Real.log R := (show 10420*v ≤ Real.exp v/(100000*v^2) from
    (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hexp])).trans hRlog
  have h64 : 8*(Real.exp v)^20 ≤ R^((1:ℝ)/64) := by
    apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hr0 _)).mp
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_exp,Real.log_rpow hr0]
    norm_num
    linarith
  let X := (1+xi)*R
  have hRX : R≤X := by dsimp [X];nlinarith only [mul_nonneg hxi.le hr0.le]
  have hXpos := hr0.trans_le hRX
  have hX2 : X≤2*R := by dsimp [X];nlinarith only [mul_le_mul_of_nonneg_right hxi1 hr0.le]
  have hXsq : X≤R^2 := hX2.trans (by nlinarith only [mul_le_mul_of_nonneg_right h2 hr0.le])
  have hlog2 : Real.log X≤2*Real.log R := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log hXpos hXsq
  have hXlog := Real.log_pos (show 1<X by linarith)
  have h63 : X^((63:ℝ)/64) ≤ xi*R := by
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hr0 ((1:ℝ)/64))).mp
    -- Express the desired upper bound as a product and cancel powers of R.
    calc
      _ ≤ (2*R)^((63:ℝ)/64)*R^((1:ℝ)/64) := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hXpos.le hX2 (by norm_num)) (Real.rpow_nonneg hr0.le _)
      _ = (2:ℝ)^((63:ℝ)/64)*R := by
        rw [Real.mul_rpow (by norm_num) hr0.le,mul_assoc,← Real.rpow_add hr0]
        norm_num
      _ ≤ 2*R := by
        apply mul_le_mul_of_nonneg_right _ hr0.le
        have hpow := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤2 by norm_num) (show (63:ℝ)/64 ≤ 1 by norm_num)
        simpa only [Real.rpow_one] using hpow
      _ ≤ xi*R*R^((1:ℝ)/64) := by
        have h1 := mul_le_mul hxil h64 (by positivity) hxi.le
        have h2' : (1/(4*(Real.exp v)^20))*(8*(Real.exp v)^20) = 2 := by
          rw [one_div,← div_eq_inv_mul,div_eq_iff (show (4*(Real.exp v)^20:ℝ) ≠ 0 by positivity)]
          ring
        rw [h2'] at h1
        nlinarith only [mul_le_mul_of_nonneg_right h1 hr0.le]
  have hc := hB X ((le_max_right _ _).trans (hR.trans hRX)) (xi*R) (mul_pos hxi hr0)
    (by dsimp [X]; linarith) h63
  rw [bin_eq_actual R xi hr0 hxi.le]
  apply le_trans _ hc
  rw [show (1:ℝ)/4 * (xi*R/Real.log R) = ((1:ℝ)/4 * (xi*R))/Real.log R by ring]
  apply (div_le_div_iff₀ hlog hXlog).2
  nlinarith only [mul_le_mul_of_nonneg_right hlog2 (mul_nonneg hxi.le hr0.le)]

#print axioms bin_eq_actual
#print axioms prime_bin_lower

/-- The source-pattern sieve transfer with its true denominator estimated internally. -/
theorem sparse_transfer_actual (L D : ℝ) (hD : 0≤D) :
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
      ((event R xi H T0 T1 C0 hP F).card:ℝ)/((primeBin R xi).card:ℝ)
        ≤ B/(Real.exp v)^500 := by
  obtain ⟨B,B0,hB,hB0,he⟩ := sparse_transfer L D (1/4) hD (by norm_num)
  obtain ⟨B1,hB1,hp⟩ := prime_bin_lower
  refine ⟨B,max B0 B1,hB,hB0.trans_le (le_max_left _ _),?_⟩
  filter_upwards [he,hp] with v h h'
  intro R xi Z hR hxi hxi1 hlog hhxi hZ hzlog H T0 T1 hH hT hT1 hsf hs hcop hHlo hHhi hm
    C0 hC0 hheight hP F hF hab
  exact h R xi Z ((le_max_left _ _).trans hR) hxi hxi1 hlog hhxi hZ hzlog H T0 T1 hH hT hT1
    hsf hs hcop hHlo hHhi hm C0 hC0 hheight hP F hF hab
    (h' R xi ((le_max_right _ _).trans hR) hxi hxi1 hlog hhxi)

#print axioms sparse_transfer_actual

/-- The paper's specific comparison, for every ε, not just 500 versus 150 in prose. -/
theorem sparse_transfer_negligible (L D ε : ℝ) (hD : 0≤D) (hε : 0<ε) :
    ∃ R0 : ℝ, 1 < R0 ∧ ∀ᶠ v : ℝ in atTop,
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
      ((event R xi H T0 T1 C0 hP F).card:ℝ)/((primeBin R xi).card:ℝ)
        ≤ ε/(Real.exp v)^150 := by
  obtain ⟨B,R0,hB,hR0,hcount⟩ := sparse_transfer_actual L D hD
  refine ⟨R0,hR0,?_⟩
  have hg : ∀ᶠ v : ℝ in atTop, B/ε ≤ (Real.exp v)^350 :=
    ((tendsto_pow_atTop (by decide : (350:ℕ)≠0)).comp Real.tendsto_exp_atTop).eventually_ge_atTop (B/ε)
  filter_upwards [hcount,hg] with v h hg'
  intro R xi Z hR hxi hxi1 hlog hhxi hZ hzlog H T0 T1 hH hT hT1 hsf hs hcop hHlo hHhi hm
    C0 hC0 hheight hP F hF hab
  apply (h R xi Z hR hxi hxi1 hlog hhxi hZ hzlog H T0 T1 hH hT hT1 hsf hs hcop hHlo hHhi hm
    C0 hC0 hheight hP F hF hab).trans
  have he : B/(Real.exp v)^350 ≤ ε := (div_le_iff₀ (by positivity)).mpr (by
    simpa only [mul_comm] using (div_le_iff₀ hε).mp hg')
  calc
    B/(Real.exp v)^500 = (B/(Real.exp v)^350)/(Real.exp v)^150 := by rw [div_div,← pow_add]
    _ ≤ _ := div_le_div_of_nonneg_right he (by positivity)

#print axioms sparse_transfer_negligible
end DotJac20261227.Eq1962SparsePrimeBin