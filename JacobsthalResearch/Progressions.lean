import JacobsthalResearch.IntervalUpper
import JacobsthalResearch.AverageResidues

open Real Filter Finset

namespace JacobsthalResearch.Interval
noncomputable section

theorem progression_upper {C u : ℝ} (hu : 2 ≤ u) (hu' : u < 3) (hC : 0 ≤ C)
    (hK : C < coefficient u) :
    ∀ᶠ H : ℕ in atTop, ∀ (Q : ℕ), 0 < Q → ∀ (b : ℤ) (S : Finset ℤ),
      InBlock S b H → (∀ p : ℕ, p.Prime → ¬ p ∣ Q → SparseAt S p) →
      (Q.totient:ℝ)/Q * S.card ≤ bound C H := by
  filter_upwards [interval_upper hu hu' hC hK] with H hh
  intro Q hQ b S h hs
  obtain ⟨T,ht,hst,hc⟩ := complete_sparse hQ hs
  exact hc.trans (hh b T (fun n hn => h n (ht hn)) hst)

/-- 推论 202 的 (1673)。H 的门槛与公差 Q 无关。 -/
theorem corollary202 :
    ∀ᶠ H : ℕ in atTop, ∀ (Q : ℕ), 0 < Q → ∀ (b : ℤ) (S : Finset ℤ),
      InBlock S b H → (∀ p : ℕ, p.Prime → ¬ p ∣ Q → SparseAt S p) →
      (Q.totient:ℝ)/Q * S.card ≤ 2 * H / (log (H:ℝ) + 43507/20000 * log (log (H:ℝ))) :=
  progression_upper (u := 2219/1000) (C := 43507/20000) (by norm_num) (by norm_num)
    (by norm_num) (by linarith [fixed_margin])

theorem prime_indices_sparse {Q : ℕ} (hQ : 0 < Q) {b : ℤ} {S : Finset ℤ}
    (h : ∀ i ∈ S, ∃ r : ℕ, r.Prime ∧ b + (Q:ℤ)*i = (r:ℤ)) :
    ∀ p : ℕ, p.Prime → ¬ p ∣ Q → SparseAt S p := by
  intro p hp hd
  obtain ⟨u,v,he⟩ := (hp.coprime_iff_not_dvd.mpr hd).isCoprime
  have heq : Int.ModEq (p:ℤ) (b + (Q:ℤ)*(-b*v)) 0 := by
    apply Int.modEq_zero_iff_dvd.mpr
    exact ⟨b*u,by linear_combination -b * he⟩
  refine ⟨-b*v,card_le_one.mpr ?_⟩
  have hf (i : ℤ) (hi : i ∈ S.filter (fun i => Int.ModEq (p:ℤ) i (-b*v))) :
      b + (Q:ℤ)*i = p := by
    obtain ⟨his,him⟩ := mem_filter.mp hi
    obtain ⟨r,hr,hr'⟩ := h i his
    have hmod := ((Int.ModEq.refl b).add (him.mul_left (Q:ℤ))).trans heq
    rw [hr',Int.modEq_zero_iff_dvd,Int.natCast_dvd_natCast,Nat.prime_dvd_prime_iff_eq hp hr] at hmod
    rw [hr',hmod]
  intro i hi j hj
  exact mul_left_cancel₀ (by exact_mod_cast hQ.ne' : (Q:ℤ) ≠ 0)
    (add_left_cancel ((hf i hi).trans (hf j hj).symm))

theorem prime_indices_upper :
    ∀ᶠ H : ℕ in atTop, ∀ Q : ℕ, 0 < Q → ∀ (b a : ℤ) (S : Finset ℤ),
      InBlock S a H → (∀ i ∈ S, ∃ r : ℕ, r.Prime ∧ b + (Q:ℤ)*i = (r:ℤ)) →
      (Q.totient:ℝ)/Q * S.card ≤ bound (43507/20000) H := by
  filter_upwards [corollary202] with H hh
  exact fun Q hQ b a S h hs => hh Q hQ a S h (prime_indices_sparse hQ hs)

/-- 实数区间 (x,x+y] 中属于 b 模 Q 的全部素数。 -/
def primesIn (x y : ℝ) (Q : ℕ) (b : ℤ) :=
  (Nat.primesLE ⌊x+y⌋₊).filter (fun p : ℕ => x < (p:ℝ) ∧ Int.ModEq (Q:ℤ) (p:ℤ) b)

theorem mem_primesIn {x y : ℝ} {Q p : ℕ} {b : ℤ} :
    p ∈ primesIn x y Q b ↔
      p.Prime ∧ x < (p:ℝ) ∧ (p:ℝ) ≤ x+y ∧ Int.ModEq (Q:ℤ) (p:ℤ) b := by
  rw [primesIn,mem_filter,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨h,hp⟩,hx,hm⟩
    exact ⟨hp,hx,(Nat.le_floor_iff' hp.ne_zero).mp h,hm⟩
  · rintro ⟨hp,hx,hu,hm⟩
    exact ⟨⟨Nat.le_floor hu,hp⟩,hx,hm⟩

theorem index_block (x y : ℝ) {Q : ℕ} (hQ : 0 < Q) (b : ℤ) :
    ∃ (a : ℤ) (S : Finset ℤ), InBlock S a ⌈y / Q⌉₊ ∧ S.card = (primesIn x y Q b).card ∧
      ∀ i ∈ S, ∃ r : ℕ, r.Prime ∧ b + (Q:ℤ)*i = (r:ℤ) := by
  let P := primesIn x y Q b
  let f := fun p : ℕ => ((p:ℤ) - b) / (Q:ℤ)
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have he (p : ℕ) (hp : p ∈ P) : b + (Q:ℤ) * f p = (p:ℤ) := by
    dsimp only [f]
    rw [Int.mul_ediv_cancel' (mem_primesIn.mp hp).2.2.2.symm.dvd]
    ring
  refine ⟨⌊(x-b)/Q⌋+1, P.image f,?_,card_image_iff.mpr ?_,?_⟩
  · intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    have hi : (b:ℝ) + Q * (f p:ℝ) = p := by exact_mod_cast he p hp
    obtain ⟨_,hx,hy,_⟩ := mem_primesIn.mp hp
    have h₁ : ⌊(x-b)/Q⌋ < f p := Int.floor_lt.mpr ((div_lt_iff₀ hq).mpr (by linarith))
    have h₂ : f p ≤ ⌊(x-b)/Q⌋ + (⌈y / Q⌉₊:ℤ) := by
      rw [← Int.floor_add_natCast, Int.le_floor]
      have ht := (div_le_iff₀ hq).mp (Nat.le_ceil (y / Q))
      field_simp
      linarith
    omega
  · intro p hp q hq heq
    have hh := he p hp
    rw [heq, he q hq] at hh
    exact_mod_cast hh.symm
  · intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact ⟨p,(mem_primesIn.mp hp).1,he p hp⟩

theorem ceil_bound {C K : ℝ} (hC : 0 ≤ C) (hk : C < K) :
    ∀ᶠ t : ℝ in atTop, bound K ⌈t⌉₊ ≤ bound C t := by
  have h0 : 0 < 1+C := by linarith
  have h1 := isLittleO_log_id_atTop.tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually_gt_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1,
    h1.eventually_le_const (show 0 < (K-C)/(1+C) by exact div_pos (sub_pos.mpr hk) h0)]
    with t ht hl hll hsmall
  change 1 ≤ log (log t) at hll
  have hp : 0 < t := zero_lt_one.trans ht
  have ha := (div_le_div_iff₀ hp h0).mp hsmall
  have hc : t ≤ ⌈t⌉₊ := Nat.le_ceil t
  have hd := D_pos hC hl
  have hK : 0 ≤ K := hC.trans hk.le
  have hdu := D_mono hK ht hc
  have hdk := (D_pos hK hl).trans_le hdu
  have hdiff : D C t ≤ t * (D K t - D C t) := by
    have ht' := log_le_sub_one_of_pos (show 0 < log t by linarith)
    have hh : D K t - D C t = (K-C)*log (log t) := by unfold D; ring
    rw [hh]
    calc
      _ ≤ log t * (1+C) := by unfold D; nlinarith
      _ ≤ (K-C) * t := ha
      _ ≤ t * ((K-C) * log (log t)) := by
        rw [mul_comm (K-C) t, ← mul_assoc]
        exact le_mul_of_one_le_right (mul_nonneg hp.le (sub_pos.mpr hk).le) hll
  rw [bound,bound,div_le_div_iff₀ hdk hd]
  have hu := Nat.ceil_lt_add_one hp.le
  nlinarith [mul_le_mul_of_nonneg_right hu.le hd.le,mul_le_mul_of_nonneg_left hdu hp.le]

theorem ceil_tendsto : Tendsto (fun x : ℝ => ⌈x⌉₊) atTop atTop := by
  refine tendsto_atTop.2 (fun n => ?_)
  filter_upwards [eventually_ge_atTop (n:ℝ)] with x hx
  exact_mod_cast hx.trans (Nat.le_ceil x)

/-- 公式 (1674)。门槛只限制 y/Q，同时允许任意整数 b。 -/
theorem primes_in_progression :
    ∃ R : ℝ, 0 < R ∧ ∀ (x y : ℝ) (Q : ℕ) (b : ℤ),
      0 ≤ x → 0 < Q → R ≤ y/Q →
        ((primesIn x y Q b).card:ℝ) ≤
          2*y / ((Q.totient:ℝ)*(log (y/Q) + 43507/20000 * log (log (y/Q)))) := by
  let C : ℝ := 43507/20000
  have hc : 0 ≤ C := by norm_num [C]
  have hk : C < coefficient (2219/1000) := by dsimp [C]; linarith [fixed_margin]
  obtain ⟨K,hCK,hK⟩ := exists_between hk
  have hi := ceil_tendsto.eventually (progression_upper (by norm_num) (by norm_num)
    (hc.trans hCK.le) hK)
  obtain ⟨R,hr⟩ := eventually_atTop.mp (hi.and (ceil_bound hc hCK))
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro x y Q b _hx hQ hy
  have hh := hr (y/Q) ((le_max_left _ _).trans hy)
  obtain ⟨a,S,hs,hcard,hp⟩ := index_block x y hQ b
  have hh' := (hh.1 Q hQ a S hs (prime_indices_sparse hQ hp)).trans hh.2
  rw [hcard] at hh'
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hφ : 0 < (Q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
  calc
    _ ≤ bound C (y/Q) / ((Q.totient:ℝ)/Q) := by
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact hh'
    _ = 2*y / ((Q.totient:ℝ) * D C (y/Q)) := by unfold bound; field_simp

/-- 方便与其他上界取较小者。 -/
theorem primes_upper_eventually :
    ∀ᶠ t : ℝ in atTop, ∀ (x : ℝ) (Q : ℕ) (b : ℤ), 0 ≤ x → 0 < Q →
      ((primesIn x (t*Q) Q b).card:ℝ) ≤ (Q:ℝ)/Q.totient * bound (43507/20000) t := by
  obtain ⟨R,_,hr⟩ := primes_in_progression
  filter_upwards [eventually_ge_atTop R] with t ht
  intro x Q b hx hQ
  have hq : (Q:ℝ) ≠ 0 := by positivity
  have he := hr x (t*Q) Q b hx hQ (by rwa [mul_div_cancel_right₀ _ hq])
  rw [mul_div_cancel_right₀ _ hq] at he
  unfold bound D
  exact he.trans_eq (by rw [← div_div]; ring)

end
end JacobsthalResearch.Interval
