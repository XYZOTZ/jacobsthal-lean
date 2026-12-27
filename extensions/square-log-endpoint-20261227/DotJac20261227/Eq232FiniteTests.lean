import Mathlib

/-! The exact finite probability union and moment-to-tail step used in
Lemma 232, with the actual two thresholds and varying moment order.
Invalid outside states never enter any test. No claim of (1941)/(1944). -/
open Finset
open scoped BigOperators
namespace DotJac20261227.Eq232FiniteTests
noncomputable section

def above {Ω : Type*} (S : Finset Ω) (X : Ω → ℝ) (T : ℝ) : Finset Ω :=
  S.filter (fun ω => T < X ω)

theorem count_above {Ω : Type*} (S : Finset Ω) (X : Ω → ℝ) (T : ℝ) (k : ℕ)
    (hT : 0 ≤ T) (hX : ∀ ω ∈ S, 0 ≤ X ω) :
    ((above S X T).card:ℝ) * T^k ≤ ∑ ω ∈ S, (X ω)^k := by
  classical
  calc
    _ = ∑ _ω ∈ above S X T, T^k := by simp
    _ ≤ ∑ ω ∈ above S X T, (X ω)^k := by
      apply Finset.sum_le_sum
      intro ω hω
      exact pow_le_pow_left₀ hT ((Finset.mem_filter.mp hω).2.le) k
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun ω hω _ => pow_nonneg (hX ω hω) _)

/-- A single 1933 deviation, assuming the *central* second-moment estimate
with e.g. exponent 1000. Constants and the population are explicit. -/
theorem variance_to_tail {Ω : Type*} (S : Finset Ω) (W : Ω → ℝ) (a M w C : ℝ)
    (hM : 0 < M) (hw : 0 < w)
    (hvar : ∑ ω ∈ S, (W ω - a)^2 ≤ S.card * (C*M^2/w^1000)) :
    ((above S (fun ω => |W ω - a|) (M / w^6)).card:ℝ) ≤ S.card * (C / w^988) := by
  have h := count_above S (fun ω => |W ω - a|) (M/w^6) 2 (by positivity) (fun ω _ => abs_nonneg _)
  simp only [sq_abs] at h
  apply (le_of_mul_le_mul_right ?_ (show 0<(M/w^6)^2 by positivity))
  calc
    _ ≤ S.card * (C*M^2/w^1000) := h.trans hvar
    _ = _ := by field_simp

/-- A single 1934 upper-tail event at the k_x-th moment; k may depend
on both the actual prime and its log-scale band. -/
theorem higher_to_tail {Ω : Type*} (S : Finset Ω) (H : Ω → ℝ) (M w : ℝ) (k : ℕ)
    (hM : 0 < M) (hw : 0 < w) (hH : ∀ ω ∈ S, 0 ≤ H ω)
    (hmom : ∑ ω ∈ S, (H ω)^k ≤ S.card * (M*w^23)^k) :
    ((above S H (M*w^25)).card:ℝ) ≤ S.card / (w^(2*k)) := by
  have h := count_above S H (M*w^25) k (by positivity) hH
  apply (le_of_mul_le_mul_right ?_ (show 0<(M*w^25)^k by positivity))
  calc
    _ ≤ S.card * (M*w^23)^k := h.trans hmom
    _ = _ := by
      rw [mul_pow,mul_pow,div_mul_eq_mul_div]
      apply (eq_div_iff (pow_pos hw _).ne').mpr
      calc
        _ = S.card * M^k * ((w^23)^k * (w^2)^k) := by rw [pow_mul]; ring
        _ = _ := by rw [← mul_pow,← pow_add]; ring

/-- Exact union numerator. The level and band multiplicity must be summed
with the exponent for that band; replacing *all* by a single tail would
lose the factor needed for enormous finite modulus support. -/
theorem joint_union {Ω B H : Type*} [DecidableEq Ω] [DecidableEq B] [DecidableEq H]
    (S : Finset Ω) (bs : Finset B) (hs : Finset H)
    (W : B → Ω → ℝ) (a : B → ℝ) (Y : H → Ω → ℝ) (k : H → ℕ) (M w C : ℝ)
    (hM : 0 < M) (hw : 0 < w) (hY : ∀ j ∈ hs, ∀ ω ∈ S, 0 ≤ Y j ω)
    (hvar : ∀ i ∈ bs, ∑ ω ∈ S, (W i ω-a i)^2 ≤ S.card * (C*M^2/w^1000))
    (hmom : ∀ j ∈ hs, ∑ ω ∈ S, (Y j ω)^(k j) ≤ S.card * (M*w^23)^(k j)) :
    (((bs.biUnion (fun i => above S (fun ω => |W i ω - a i|) (M/w^6))) ∪
      (hs.biUnion (fun j => above S (Y j) (M*w^25)))).card:ℝ) ≤
      S.card * ((bs.card:ℝ)*(C/w^988) + ∑ j ∈ hs, 1/w^(2*k j)) := by
  classical
  let X (i : B) := above S (fun ω => |W i ω - a i|) (M/w^6)
  let Z (j : H) := above S (Y j) (M*w^25)
  have hb : ((bs.biUnion X).card:ℝ) ≤ ∑ i ∈ bs, ((X i).card:ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  have hh : ((hs.biUnion Z).card:ℝ) ≤ ∑ j ∈ hs, ((Z j).card:ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  have hu : (((bs.biUnion X) ∪ (hs.biUnion Z)).card:ℝ) ≤ (bs.biUnion X).card + (hs.biUnion Z).card := by
    exact_mod_cast Finset.card_union_le _ _
  have hb' := hb.trans (Finset.sum_le_sum (s := bs) (fun i hi => variance_to_tail S _ _ _ _ _ hM hw (hvar i hi)))
  have hh' := hh.trans (Finset.sum_le_sum (s := hs) (fun j hj => higher_to_tail S _ _ _ _ hM hw (hY j hj) (hmom j hj)))
  change (((bs.biUnion X) ∪ (hs.biUnion Z)).card:ℝ) ≤ _
  apply (hu.trans (add_le_add hb' hh')).trans_eq
  simp only [sum_const,nsmul_eq_mul,mul_add,Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro j _
    ring

/-- When k_x ≥ 1000(floor x + 1), each (layer,band) contributes
at most w^-998 even after summing over up to w^(2(j+1)) (prime,b) choices. -/
theorem one_band {H : Type*} (hs : Finset H) (w : ℝ) (hw : 1 ≤ w) (j : ℕ) (k : H → ℕ)
    (hn : (hs.card:ℝ) ≤ w^(2*(j+1)))
    (hk : ∀ b ∈ hs, 1000*(j+1) ≤ k b) :
    ∑ b ∈ hs, 1/w^(2*k b) ≤ 1/w^998 := by
  have hp : 0 < w := lt_of_lt_of_le zero_lt_one hw
  calc
    _ ≤ ∑ _ ∈ hs, 1/w^(2*(j+1)+998) := by
      apply Finset.sum_le_sum
      intro b hb
      apply one_div_le_one_div_of_le (pow_pos hp _)
      apply pow_le_pow_right₀ hw
      have := hk b hb
      omega
    _ = (hs.card:ℝ)/w^(2*(j+1)+998) := by simp [div_eq_mul_inv]
    _ ≤ w^(2*(j+1))/w^(2*(j+1)+998) := div_le_div_of_nonneg_right hn (pow_pos hp _).le
    _ = _ := by rw [pow_add]; field_simp


/-- Absorb the true number of tests per logarithmic band before summing over
the O(v²) (level,band) pairs, here bounded by w². -/
theorem full_test_budget {Ω B J H : Type*} [DecidableEq Ω] [DecidableEq B] [DecidableEq H]
    [DecidableEq J] (S : Finset Ω) (bs : Finset B) (hs : Finset H) (bands : Finset J)
    (band : H→J) (index : J→ℕ) (W : B→Ω→ℝ) (a : B→ℝ) (Y : H→Ω→ℝ)
    (k : H→ℕ) (M w C : ℝ) (hM : 0<M) (hw : 1≤w) (hC : 0≤C)
    (hY : ∀ j∈hs,∀ ω∈S,0≤Y j ω)
    (hvar : ∀ i∈bs,∑ ω∈S,(W i ω-a i)^2≤S.card*(C*M^2/w^1000))
    (hmom : ∀ j∈hs,∑ ω∈S,(Y j ω)^(k j)≤S.card*(M*w^23)^(k j))
    (hmaps : ∀ j∈hs,band j∈bands)
    (hbs : (bs.card:ℝ)≤w^2) (hjs : (bands.card:ℝ)≤w^2)
    (hn : ∀ l∈bands,((hs.filter (band · = l)).card:ℝ)≤w^(2*(index l+1)))
    (hk : ∀ j∈hs,1000*(index (band j)+1)≤k j) :
    (((bs.biUnion (fun i => above S (fun ω => |W i ω - a i|) (M/w^6))) ∪
      (hs.biUnion (fun j => above S (Y j) (M*w^25)))).card:ℝ) ≤ S.card*((C+1)/w^500) := by
  classical
  have wp : 0<w := lt_of_lt_of_le zero_lt_one hw
  have hn' : ∑j∈hs,1/w^(2*k j) ≤ (bands.card:ℝ)/w^998 := by
    calc
      _ = ∑ l ∈ bands, ∑ j ∈ hs.filter (fun j => band j=l), 1/w^(2*k j) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ _∈bands,1/w^998 := by
        apply Finset.sum_le_sum
        intro l hl
        apply one_band _ w hw (index l) k (hn l hl)
        intro j hj
        obtain ⟨hj,he⟩:=Finset.mem_filter.mp hj
        simpa only [← he] using hk j hj
      _ = _ := by simp [div_eq_mul_inv]
  have sparse (b : ℝ) (hb : b≤w^2) (e : ℕ) (he : 502≤e) : b/w^e ≤ 1/w^500 := by
    apply (div_le_div_iff₀ (pow_pos wp e) (pow_pos wp 500)).mpr
    rw [one_mul]
    calc
      _ ≤ w^2*w^500 := mul_le_mul_of_nonneg_right hb (pow_pos wp 500).le
      _ = w^502 := by ring
      _ ≤ _ := pow_le_pow_right₀ hw he
  apply (joint_union S bs hs W a Y k M w C hM wp hY hvar hmom).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hb := mul_le_mul_of_nonneg_right (sparse _ hbs 988 (by decide)) hC
  have hh := hn'.trans (sparse _ hjs 998 (by decide))
  calc
    _ ≤ (1/w^500)*C + 1/w^500 := by
       rw [show (bs.card:ℝ)*(C/w^988) = ((bs.card:ℝ)/w^988)*C by ring]
       exact add_le_add hb hh
    _ = _ := by ring

end
end DotJac20261227.Eq232FiniteTests
#print axioms DotJac20261227.Eq232FiniteTests.variance_to_tail
#print axioms DotJac20261227.Eq232FiniteTests.higher_to_tail
#print axioms DotJac20261227.Eq232FiniteTests.joint_union
#print axioms DotJac20261227.Eq232FiniteTests.one_band
#print axioms DotJac20261227.Eq232FiniteTests.full_test_budget
