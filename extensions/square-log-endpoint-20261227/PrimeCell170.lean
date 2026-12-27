import ReadyGain
import PinnedReference
open Real Set MeasureTheory Filter
namespace JacobsthalQueue.Cell
noncomputable section
def next (a p : ℝ) := a*p/(p-1)
theorem next_pos {a p : ℝ} (ha : 0<a) (hp : 1<p) : 0<next a p := by
  unfold next;positivity
theorem next_ge {a p : ℝ} (ha : 0<a) (hp : 1<p) : a≤next a p := by
  apply (le_div_iff₀ (sub_pos.mpr hp)).mpr; nlinarith
theorem next_mass {a p : ℝ} (ha : 0<a) (hp : 1<p) (κ : ℝ) :
    κ/a-κ/(next a p)=(κ/a)/p := by
  unfold next
  have h := zero_lt_one.trans hp
  field_simp [ha.ne',h.ne',(sub_pos.mpr hp).ne'];ring

theorem reciprocal_primitive {x : ℝ} (hx : 0<x) (κ : ℝ) :
    HasDerivAt (fun y : ℝ => -κ/y) (κ/x^2) x := by
  convert (hasDerivAt_const x (-κ)).fun_div (hasDerivAt_id x) hx.ne' using 1 <;> simp <;> ring

/-- §170 (1886), with exact ratio between consecutive pre- and post-prime
coordinates. No limiting Mertens approximation enters this identity. -/
theorem prime_integral {a p : ℝ} (ha : 0<a) (hp : 1<p) (κ : ℝ) :
    (∫ x in a..next a p,κ/x^2)=(κ/a)/p := by
  have hab := next_ge ha hp
  have pos (x : ℝ) (h : x∈uIcc a (next a p)) : 0<x := by
    rw [uIcc_of_le hab] at h; exact ha.trans_le h.1
  have hi : IntervalIntegrable (fun x => κ/x^2) volume a (next a p) := by
    apply ContinuousOn.intervalIntegrable;intro x hx
    have hx0 := pos x hx;fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => reciprocal_primitive (pos x hx) κ) hi]
  linarith only [next_mass ha hp κ,show (-κ)/(next a p)-(-κ)/a=κ/a-κ/(next a p) by ring]

/-- A single retained or zeroed prime. A positive sign corresponds to the
lower side and a negative sign to the upper side. This is the analytic
one-cell implication; it does not assert any prime distribution. -/
theorem one_cell {a p κ σ v : ℝ} (ha : 0<a) (hp : 1<p) (hk : 0≤κ)
    (C H : ℝ→ℝ) (hc : ContinuousOn C (Icc a (next a p)))
    (hd : ∀ x∈Ioo a (next a p), HasDerivAt C (-κ/x^2*H x) x)
    (order : ∀ x∈Ioo a (next a p), 0≤σ*(H x-v)) :
    0≤σ*(C a-(κ/a*v)/p-C (next a p)) := by
  let G : ℝ→ℝ := fun y => σ*((κ*v)/y - C y)
  have hab := next_ge ha hp
  have cG : ContinuousOn G (Icc a (next a p)) := by
    apply ContinuousOn.const_mul
    exact (continuousOn_const.div continuousOn_id (fun x hx => (ha.trans_le hx.1).ne')).sub hc
  have hG (x : ℝ) (hx : x∈Ioo a (next a p)) :
      HasDerivAt G ((κ/x^2)*(σ*(H x-v))) x ∧ 0≤(κ/x^2)*(σ*(H x-v)) := by
    have x0 := ha.trans hx.1
    constructor
    · have h := (((hasDerivAt_const x (κ*v)).fun_div (hasDerivAt_id x) x0.ne').fun_sub (hd x hx)).const_mul σ
      convert h using 1 <;> simp [G] <;> ring
    · exact mul_nonneg (div_nonneg hk (sq_nonneg _)) (order x hx)
  have monot := Fixed.increase_on_interval hab cG hG
  dsimp [G] at monot
  have hid : σ*(C a-(κ/a*v)/p-C (next a p))=
      σ*((κ*v)/(next a p)-C (next a p))-σ*((κ*v)/a-C a) := by
    linear_combination σ*v*(next_mass ha hp κ)
  linarith only [hid,monot]

/-- The prime cells telescope regardless of repeated mesh endpoints or
empty blocks. Each price may already be zero at an omitted prime. -/
theorem mesh_sum (σ : ℝ) (c q : ℕ → ℝ) (n : ℕ)
    (h : ∀ j<n,0≤σ*(c j-q j-c (j+1))) :
    0≤σ*(c 0-(∑ j∈Finset.range n,q j)-c n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 := ih (fun j hj => h j (by omega))
    have h1 := h n (by omega)
    rw [Finset.sum_range_succ]
    nlinarith only [h0,h1]
end
end JacobsthalQueue.Cell
