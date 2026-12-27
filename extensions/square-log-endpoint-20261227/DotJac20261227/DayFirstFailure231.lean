import DotJac20261227.DayBernoulli231

open Finset Real
open scoped BigOperators
namespace DotJac20261227.DayFirstFailure231
noncomputable section
open Classical
variable {Ω:Type*} [DecidableEq Ω]

def integral (μ : Ω→ℝ) (E:Finset Ω) (Z:Ω→ℝ) := ∑ω∈E,μ ω*Z ω
def mass (μ : Ω→ℝ) (E:Finset Ω) := ∑ω∈E,μ ω

omit [DecidableEq Ω] in
/-- A Young-inequality version of the original first-failure Cauchy
step. At p*≤2 w^-60 and moment K M²w^42 it gives exactly
O(M w^-9), without a normalization by the rare failure probability. -/
theorem small_failure_loss (E F : Finset Ω) (hF:F⊆E)
    (μ Z:Ω→ℝ) (hμ:∀ω∈E,0≤μ ω) {M w K:ℝ}
    (hM:0< M) (hw:1≤ w) (_hK:0≤ K)
    (hprob:mass μ F ≤ 2/w^60)
    (hmoment:integral μ E (fun ω=>Z ω^2)≤ K*M^2*w^42) :
    -((K+1)*M/w^9)≤ integral μ F Z := by
  let D:=M*w^51
  have hw0:0< w:=zero_lt_one.trans_le hw
  have hD:0< D:=by dsimp [D];positivity
  have hpoint' (z:ℝ) : -z ≤  z^2/D+D/4 := by
    have hs:=sq_nonneg (z+D/2)
    have hbound : (-z)*D ≤  z^2+D^2/4:=by nlinarith only [hs]
    have hh := (le_div_iff₀ hD).mpr hbound
    convert hh using 1
    field_simp [hD.ne']
  have hsum : -integral μ F Z ≤ 
      integral μ F (fun ω=>Z ω^2)/D + mass μ F*(D/4) := by
    unfold integral mass
    calc
      _=∑ω∈F,μ ω*(-Z ω):=by
        rw [←sum_neg_distrib]
        apply sum_congr rfl;intro ω _;ring
      _≤∑ω∈F,(μ ω*(Z ω^2)/D+μ ω*(D/4)):=by
        apply sum_le_sum
        intro ω hω
        have hh:=mul_le_mul_of_nonneg_left (hpoint' (Z ω)) (hμ ω (hF hω))
        convert hh using 1; ring
      _=_:=by rw [sum_add_distrib,sum_div,sum_mul]
  have hmomentF : integral μ F (fun ω=>Z ω^2)≤ K*M^2*w^42 := by
    apply le_trans _ hmoment
    unfold integral
    exact sum_le_sum_of_subset_of_nonneg hF
      (fun ω hω _=>mul_nonneg (hμ ω hω) (sq_nonneg _))
  have hmain : integral μ F (fun ω=>Z ω^2)/D ≤  K*M/w^9 := by
    calc
      _≤(K*M^2*w^42)/D:=div_le_div_of_nonneg_right hmomentF hD.le
      _=_:=by dsimp [D];field_simp [hM.ne',hw0.ne']
  have hprob' : mass μ F*(D/4)≤(1/2:ℝ)*M/w^9 := by
    calc
      _≤(2/w^60)*(D/4):=mul_le_mul_of_nonneg_right hprob (by positivity)
      _=_:=by dsimp [D];field_simp [hM.ne',hw0.ne'];norm_num
  have hh : (-integral μ F Z)≤(K+1)*M/w^9 := by
    apply hsum.trans
    have hpos:0≤ M/w^9:=by positivity
    have he : (K+1)*M/w^9=K*M/w^9+M/w^9:=by ring
    rw [he]
    have hhalf : (1/2:ℝ)*M/w^9=(1/2)*(M/w^9):=by ring
    rw [hhalf] at hprob'
    linarith only [hmain,hprob',hpos]
  linarith only [hh]

/-- The true nested event difference partitions the already-passed
prefix. No moment estimate is requested at an already-failed prefix. -/
theorem integral_partition (μ Z:Ω→ℝ) (E F:Finset Ω) (hF:F⊆E) :
    integral μ E Z=integral μ F Z+integral μ (E\F) Z := by
  unfold integral
  have hh := sum_sdiff (f:=fun ω=>μ ω*Z ω) hF
  linarith only [hh]

/-- Signed first-failure telescope under the exact conditional expectation
identity already integrated over each passed prefix. This is the finite
remaining algebra of (1936)–(1938), not a claim of the actual recurrence
(which must be derived from real selected columns and row tests). -/
theorem stopped_telescope (Ωs:Finset Ω) (μ:Ω→ℝ) (hμ:∀ω∈Ωs,0≤μ ω)
    (E:ℕ→Finset Ω) (Z:ℕ→Ω→ℝ) (trunc:ℕ→ℝ) (h:ℕ)
    {M w K C:ℝ} (hM:0< M) (hw:1≤ w) (hK:0≤ K) (_hC:0≤ C)
    (hE:∀m ≤  h,E m⊆Ωs) (hnested:∀m <  h,E (m+1)⊆E m)
    (hbad:mass μ (Ωs\E h)≤2/w^60)
    (hstep:∀m <  h,integral μ (E (m+1)) (Z (m+1)) +
      integral μ (E m\E (m+1)) (Z (m+1)) -
      C*M/w^6-C*M*trunc m ≤  integral μ (E m) (Z m))
    (hmoment:∀m <  h,integral μ (E m) (fun ω=>Z (m+1) ω^2)≤ K*M^2*w^42)
    (hfinal:integral μ (E h) (Z h)=0) :
    -((h:ℝ)*(C*M/w^6+(K+1)*M/w^9)+C*M*(∑m∈range h,trunc m))≤
      integral μ (E 0) (Z 0) := by
  have hnestAll : ∀a b:ℕ,a ≤  b→b ≤  h→E b⊆E a := by
    intro a b hab
    induction b with
    | zero =>
      intro _
      have he:a=0:=by omega
      rw [he]
    | succ n ih =>
      intro hb
      by_cases he:a=n+1
      · subst a;exact Subset.rfl
      · have han:a ≤  n:=by omega
        exact (hnested n (by omega)).trans (ih han (by omega))
  have hlocal (m:ℕ) (hm:m <  h) :
      integral μ (E (m+1)) (Z (m+1))-
        (C*M/w^6+(K+1)*M/w^9)-C*M*trunc m ≤  integral μ (E m) (Z m) := by
    let F:=E m\E (m+1)
    have hFE:F⊆E m:=sdiff_subset
    have hFB:F⊆Ωs\E h:=by
      intro ω hω
      have hh:=mem_sdiff.mp hω
      exact mem_sdiff.mpr ⟨hE m hm.le hh.1,fun he=>hh.2
        (hnestAll (m+1) h (by omega) le_rfl he)⟩
    have hsmall : mass μ F ≤ 2/w^60:=by
      apply le_trans _ hbad
      unfold mass
      exact sum_le_sum_of_subset_of_nonneg hFB
        (fun ω hω _=>hμ ω (mem_sdiff.mp hω).1)
    have hLoss := small_failure_loss (E m) F hFE μ (Z (m+1))
      (fun ω hω=>hμ ω (hE m hm.le hω)) hM hw hK hsmall (hmoment m hm)
    have hS := hstep m hm
    change _≤ integral μ (E m) (Z m) at hS
    dsimp [F] at hLoss
    linarith only [hS,hLoss]
  have hsum : ∀n ≤  h,
      integral μ (E n) (Z n)-
      ((n:ℝ)*(C*M/w^6+(K+1)*M/w^9)+C*M*(∑m∈range n,trunc m))
        ≤ integral μ (E 0) (Z 0) := by
    intro n
    induction n with
    | zero=>intro _;simp
    | succ n ih=>
      intro hn
      have hi:=ih (by omega)
      have hl:=hlocal n (by omega)
      rw [sum_range_succ,Nat.cast_add,Nat.cast_one]
      linarith only [hi,hl]
  have hh:=hsum h le_rfl
  rw [hfinal,zero_sub] at hh
  exact hh

#print axioms small_failure_loss
#print axioms integral_partition
#print axioms stopped_telescope
end
end DotJac20261227.DayFirstFailure231







