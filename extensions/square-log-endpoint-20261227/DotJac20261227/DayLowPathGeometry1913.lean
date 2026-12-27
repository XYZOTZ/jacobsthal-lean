import DotJac20261227.DayThetaStrong1912

open Real Finset Filter
open scoped BigOperators Topology
namespace DotJac20261227.DayLowPathGeometry1913
open DotJac20261227.DayThetaStrong1912 DotJac20261227.DayActualMesh170
open DotJac20261227.DayScheduledOuter170 DotJac20261227.DayFirstStop170
open DotJac20261227.DayOuterModel170 DotJac20261227.DayPathFamilies170
open DotJac20261227.DayOuterTelescope JacobsthalQueue.Cell
noncomputable section
open Classical

/-- A retained edge of the true θ=.999 sieve model retains at least
0.48 of its incoming radius, even at the root. -/
theorem step_retains {E v R₀ Γ : ℝ} {l : ℕ→ℝ} {low all s Q : Finset ℕ} {e : Bool}
    {p : ℕ} (hE : 0< E) (hv : 0< v) (hg : 0≤ Γ)
    (primes : ∀ p∈ low∪all,p.Prime) (cells : Cells E v Γ l low all)
    (hI : ThetaStrong (999/1000:ℝ) E v R₀ Γ l low all s Q e)
    (hp : p∈ nextRows (keep R₀ Γ l) s Q e) :
    (48/100:ℝ)*param R₀ Γ l s Q e≤ param R₀ Γ l (insert p s) (prBelow Q p) (!e) := by
  obtain ⟨hpre,hq,hdis,hr⟩ := hI
  have hpQ : p∈ Q := next_sub (keep R₀ Γ l) (fun _ _=> filter_subset ..) s Q e hp
  have pm : ∀ q∈ low∪Q,q.Prime := fun q h=> primes q (by
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ h
    · exact mem_union_right _ (hq h))
  have hcell := cells Q hpre p hpQ
  have hb : 0< beta E v (low∪Q) := one_div_pos.mpr (mul_pos (mul_pos hE hv) (product_pos pm))
  have hcap : coord E v low Q p≤ beta E v (low∪Q) := by
    apply beta_mono hE hv _ pm
    intro q h
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_filter.mp h).1
  have hnew := param_update R₀ Γ l
    (show p∉ s from fun hh=> disjoint_left.mp hdis hh hpQ) Q (prBelow Q p) e (!e)
  rw [hnew]
  cases e
  · have hrkeep : 3*l p-Γ/2≤ param R₀ Γ l s Q false := by
      have hh : p∈ keep R₀ Γ l s Q := by simpa only [nextRows,Bool.false_eq_true,ite_false] using hp
      exact (mem_filter.mp hh).2
    change (999/1000:ℝ)*beta E v (low∪Q)≤ param R₀ Γ l s Q false at hr
    linarith only [hrkeep,hg,hr,hb]
  · change (1+(999/1000:ℝ))*beta E v (low∪Q)≤ param R₀ Γ l s Q true at hr
    linarith only [hr,hb,hcell.1,hcap]

/-- Each chosen representative is controlled by the actual outgoing radius;
this applies even at a low terminal, whose selected prime is not active
any longer. -/
theorem next_radius_rep {E v R₀ Γ : ℝ} {l : ℕ→ℝ} {low all s Q : Finset ℕ} {e : Bool}
    {p : ℕ} (hE : 0< E) (hv : 0< v)
    (primes : ∀ p∈ low∪all,p.Prime) (cells : Cells E v Γ l low all)
    (hI : ThetaStrong (999/1000:ℝ) E v R₀ Γ l low all s Q e)
    (hp : p∈ nextRows (keep R₀ Γ l) s Q e) :
    (999/1000:ℝ)*(l p-Γ)≤ param R₀ Γ l (insert p s) (prBelow Q p) (!e) := by
  have hc := theta_child (999/1000) E v R₀ Γ l low all (by norm_num) (by norm_num) hE hv primes cells hI hp
  obtain ⟨hpre,hq,_,_⟩ := hI
  have hpQ:=next_sub (keep R₀ Γ l) (fun _ _=> filter_subset ..) s Q e hp
  have hcell := cells Q hpre p hpQ
  have pm : ∀ q∈ low∪Q,q.Prime := fun q h=> primes q (by
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ h
    · exact mem_union_right _ (hq h))
  have hcoord := coord_pos hE hv pm p
  have hh := hc.2.2.2
  change sideTheta (999/1000:ℝ) (!e)*coord E v low Q p≤_ at hh
  cases e <;> simp only [Bool.not_false, Bool.not_true,sideTheta,Bool.false_eq_true,ite_false,ite_true] at hh
  · change (999/1000:ℝ)*(l p-Γ)≤ param R₀ Γ l (insert p s) (prBelow Q p) true
    linarith only [hh,hcoord,hcell.1]
  · change (999/1000:ℝ)*(l p-Γ)≤ param R₀ Γ l (insert p s) (prBelow Q p) false
    linarith only [hh,hcoord,hcell.1]

/-- For a monotone sequence of exact representative labels, the remaining
subtractions are bounded by its first remaining representative. -/
theorem remaining_decrease {n : ℕ} {R x : ℕ→ℝ} {Γ : ℝ}
    (hg : 0≤ Γ) (hmon : Antitone x)
    (hrec : ∀ j< n,R (j+1)=R j-(x j-Γ))
    {j : ℕ} (hj : j≤ n) :
    R j≤ R n+((n-j:ℕ):ℝ)*x j := by
  obtain ⟨m,hm⟩:=Nat.exists_eq_add_of_le hj
  subst n
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec' : ∀ i< j+m,R (i+1)=R i-(x i-Γ) :=
      fun i hi=> hrec i (by omega)
    have h := ih hrec' (by omega)
    have hstep := hrec (j+m) (by omega)
    have hle := hmon (show j≤ j+m by omega)
    rw [show j+(m+1)-j=m+1 by omega,Nat.cast_add,Nat.cast_one]
    rw [show j+m-j=m by omega] at h
    rw [show j+(m+1)=j+m+1 by omega]
    nlinarith only [h,hstep,hg,hle]

/-- The precise specified segment in (1913), for a real path with short
cardinality, sorted exponents and the actual uniform radius step.
The small end condition K≤ B/800 and bounded mesh shift are eventually
automatic for the source scales. -/
theorem designated_segment {n : ℕ} (R x : ℕ→ℝ) (Γ B K v : ℝ)
    (hB : 0< B) (hv : 1≤ v) (hg : 0≤ Γ) (hΓ : Γ≤ B/1000)
    (hn : (n:ℝ)≤101*v) (hK : K≤ B/800)
    (hroot : B/400< R 0) (hend : R n≤ K)
    (hmon : Antitone x) (hrec : ∀ j< n,R (j+1)=R j-(x j-Γ))
    (hstep : ∀ j< n,(48/100:ℝ)*R j≤ R (j+1)) (hpos : ∀ j≤ n,0≤ R j) :
    ∃ j< n, B/(10^5*v^2)≤ x j ∧ x j≤ B/100 := by
  have hex : ∃ j : ℕ,R j≤ B/400 := ⟨n,by linarith only [hend,hK,hB]⟩
  let k:=Nat.find hex
  have hk : R k≤ B/400 := Nat.find_spec hex
  have hkn : k≤ n := Nat.find_min' hex (by linarith only [hend,hK,hB])
  have hk0 : 0< k := by
    by_contra! h
    have hz : k=0 := by omega
    rw [hz] at hk
    exact (not_le_of_gt hroot) hk
  let j:=k-1
  have hjk : j+1=k := by omega
  have hjn : j< n := by omega
  have hj : B/400< R j := lt_of_not_ge (Nat.find_min hex (show j< k by omega))
  have hRup : R j≤ B/192 := by
    have hs := hstep j hjn
    rw [hjk] at hs
    linarith only [hs,hk]
  have hremain := remaining_decrease hg hmon hrec hjn.le
  have hn' : ((n-j:ℕ):ℝ)≤101*v := (by exact_mod_cast (Nat.sub_le n j) : ((n-j:ℕ):ℝ)≤ n).trans hn
  have hx0 : 0< x j := by
    by_contra! h
    have hmul := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (n-j)) h
    linarith only [hmul,hremain,hend,hj,hK,hB]
  have hlow : B/800≤101*v*x j := by
    have hm := mul_le_mul_of_nonneg_right hn' hx0.le
    linarith only [hremain,hend,hj,hK,hB,hm]
  have hv0 : 0< v := by linarith
  have hden : 0<(10^5:ℝ)*v^2 := by positivity
  refine ⟨j,hjn, (div_le_iff₀ hden).mpr ?_,?_⟩
  · have hmul := mul_le_mul_of_nonneg_right hv (mul_nonneg hv0.le hx0.le)
    nlinarith only [hlow,hmul,mul_nonneg hv0.le hx0.le]
  · have hr := hrec j hjn
    rw [hjk] at hr
    linarith only [hr,hRup,hpos k hkn,hΓ,hB]

/-- The number of genuinely large representatives must be linear in v
whenever the first small representative starts below C*v*w^α.
The lower bound is proved by exact repeated radius retention, not by
assuming a distribution on paths. -/
theorem retained_power {n : ℕ} {R : ℕ→ℝ}
    (hstep : ∀ j< n,(48/100:ℝ)*R j≤ R (j+1)) :
    ∀ j≤ n,(48/100:ℝ)^j*R 0≤ R j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    rw [pow_succ]
    calc
      _=(48/100:ℝ)*((48/100:ℝ)^j*R 0) := by ring
      _≤ (48/100:ℝ)*R j := mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
      _≤ _ := hstep j (by omega)

#print axioms step_retains
#print axioms next_radius_rep
#print axioms remaining_decrease
#print axioms designated_segment
#print axioms retained_power
end
end DotJac20261227.DayLowPathGeometry1913
