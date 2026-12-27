import DotJac20261227.MorningStopTrace177
import DotJac20261227.Eq1909ActualResiduals

namespace DotJac20261227.Eq1952RationalTable
open Set Finset Filter Real
open scoped BigOperators Topology
open DotJac20261227.MorningStopTrace177
noncomputable section
open Classical

def reduced (f:Fraction):Prop:=0<f.2 ∧ Nat.Coprime f.1.natAbs f.2
def common (P:Finset ℕ) (A:ℕ→ℤ) (f g:Fraction):Finset ℕ:=
  P.filter (fun p=>agrees A f p ∧ agrees A g p)
def support (P:Finset ℕ) (A:ℕ→ℤ) (f:Fraction):Finset ℕ:=P.filter (agrees A f)
def cross (f g:Fraction):ℤ:=(f.2:ℤ)*g.1-(g.2:ℤ)*f.1

/-- Positive reduced numerator/denominator pairs are unique. -/
theorem cross_nonzero {f g:Fraction} (hf:reduced f) (hg:reduced g) (hne:f≠g):cross f g≠0:=by
  intro h
  have he:(f.2:ℤ)*g.1=(g.2:ℤ)*f.1:=sub_eq_zero.mp h
  have habs:=congrArg Int.natAbs he
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at habs
  have hfg:f.2∣g.2:=hf.2.symm.dvd_of_dvd_mul_right (by rw [←habs]; exact dvd_mul_right _ _)
  have hgf:g.2∣f.2:=hg.2.symm.dvd_of_dvd_mul_right (by rw [habs]; exact dvd_mul_right _ _)
  have hd:f.2=g.2:=Nat.dvd_antisymm hfg hgf
  rw [hd] at he
  have hpos:0<(g.2:ℤ):=by exact_mod_cast hg.1
  have hn:f.1=g.1:=by nlinarith only [he,hpos]
  exact hne (Prod.ext hn hd)

/-- Literal selected prime residues imply cross-difference divisibility. -/
theorem common_divides {A:ℕ→ℤ} {f g:Fraction} {p:ℕ}
    (hf:agrees A f p) (hg:agrees A g p): p∣(cross f g).natAbs := by
  have h:(p:ℤ)∣(g.2:ℤ)*((f.2:ℤ)*A p-f.1)-(f.2:ℤ)*((g.2:ℤ)*A p-g.1):=
    dvd_sub (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_right hg _)
  have he:(g.2:ℤ)*((f.2:ℤ)*A p-f.1)-(f.2:ℤ)*((g.2:ℤ)*A p-g.1)=cross f g:=by
    unfold cross
    ring
  rw [he] at h
  exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)

/-- Distinct actual fractions share only true prime factors of their
nonzero determinant; no independence or arbitrary intersection premise. -/
theorem common_power_le (P:Finset ℕ) (A:ℕ→ℤ) (f g:Fraction) {R:ℝ}
    (hR:0<R) (hp:∀p∈P,p.Prime ∧ R≤(p:ℝ))
    (hf:reduced f) (hg:reduced g) (hne:f≠g):
    R^(common P A f g).card ≤ ((cross f g).natAbs:ℝ) := by
  let S:=common P A f g
  let n:ℕ:=(cross f g).natAbs
  have hn:n≠0:=Int.natAbs_ne_zero.mpr (cross_nonzero hf hg hne)
  have hs:S⊆n.primeFactors:=by
    intro p h
    obtain ⟨hP,hf,hg⟩:=mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨(hp p hP).1,common_divides hf hg,hn⟩
  have hd:(∏p∈S,p)∣n:=(Finset.prod_dvd_prod_of_subset S n.primeFactors id hs).trans (Nat.prod_primeFactors_dvd n)
  have hbound:(∏p∈S,p)≤n:=Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
  calc
    _ = ∏p∈S,R := by simp [S]
    _ ≤ ∏p∈S,(p:ℝ) := by
      apply Finset.prod_le_prod₀
      · intro p _; exact hR.le
      · intro p h;exact (hp p (mem_filter.mp h).1).2
    _ ≤ _ := by rw [←Nat.cast_prod]; exact_mod_cast hbound

/-- Pairwise intersections are bounded by the true cross difference through
its size and the actual lower endpoint R. -/
theorem common_log_bound (P:Finset ℕ) (A:ℕ→ℤ) (f g:Fraction) {R L:ℝ}
    (hR:1<R) (hp:∀p∈P,p.Prime ∧ R≤(p:ℝ))
    (hf:reduced f) (hg:reduced g) (hne:f≠g)
    (hcross:((cross f g).natAbs:ℝ)≤Real.exp L):
    ((common P A f g).card:ℝ)≤L/Real.log R := by
  have hr0:=zero_lt_one.trans hR
  have hpos:0<R^(common P A f g).card:=pow_pos hr0 _
  have h:=Real.log_le_log hpos ((common_power_le P A f g hr0 hp hf hg hne).trans hcross)
  rw [Real.log_pow,Real.log_exp] at h
  exact (le_div_iff₀ (Real.log_pos hR)).mpr h

def hit (A:ℕ→ℤ) (p:ℕ) (f:Fraction):ℝ:=if agrees A f p then 1 else 0
def joint (A:ℕ→ℤ) (p:ℕ) (f g:Fraction):ℝ:=
  if f≠g ∧ agrees A f p ∧ agrees A g p then 1 else 0

lemma hit_nonneg (A:ℕ→ℤ) (p:ℕ) (f:Fraction):0≤hit A p f:=by
  unfold hit
  split <;> norm_num
lemma joint_nonneg (A:ℕ→ℤ) (p:ℕ) (f g:Fraction):0≤joint A p f g:=by
  unfold joint
  split <;> norm_num

/-- Pointwise Bonferroni bound using ordered marked pairs. If any fraction
hits, mark exactly one and charge every extra hit to its genuine pair. -/
theorem one_prime_incidence (T:Finset Fraction) (A:ℕ→ℤ) (p:ℕ):
    (∑f∈T,hit A p f)≤1+∑f∈T,∑g∈T,joint A p f g := by
  by_cases h:∃f∈T,agrees A f p
  · obtain ⟨f,hf,ha⟩:=h
    have h₁:(∑g∈T.erase f,hit A p g)≤∑g∈T,joint A p f g:=by
      calc
        _ = ∑g∈T.erase f,joint A p f g:=by
          apply sum_congr rfl
          intro g hg
          have hne:f≠g:=(mem_erase.mp hg).1.symm
          simp [hit,joint,hne,ha]
        _ ≤ _:=sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun g _ _=>joint_nonneg ..)
    have h₂:(∑g∈T,joint A p f g)≤∑f∈T,∑g∈T,joint A p f g:=
      single_le_sum (f:=fun f:Fraction=>∑g∈T,joint A p f g) (fun f _=>sum_nonneg (fun g _=>joint_nonneg ..)) hf
    rw [←sum_erase_add _ _ hf,show hit A p f=1 by simp [hit,ha],add_comm]
    gcongr
    exact h₁.trans h₂
  · have hz:∀f∈T,hit A p f=0:=by
      intro f hf
      have hn:¬agrees A f p:=fun h' =>h ⟨f,hf,h'⟩
      simp [hit,hn]
    rw [sum_eq_zero hz]
    exact add_nonneg zero_le_one (sum_nonneg (fun f _=>sum_nonneg (fun g _=>joint_nonneg ..)))

lemma support_sum (P:Finset ℕ) (A:ℕ→ℤ) (f:Fraction):
    ((support P A f).card:ℝ)=∑p∈P,hit A p f:=by
  symm
  unfold hit support
  rw [←sum_filter]
  simp

lemma joint_sum (P:Finset ℕ) (A:ℕ→ℤ) (f g:Fraction):
    (∑p∈P,joint A p f g)≤(common P A f g).card := by
  unfold joint
  by_cases h:f=g
  · simp [h]
  · simp [h,common]

/-- Uniform actual finite incidence bound with all overlap overcount
retained. This avoids assuming disjoint prime supports. -/
theorem support_sum_le (P:Finset ℕ) (A:ℕ→ℤ) (T:Finset Fraction) (L:ℝ) (hL:0≤L)
    (hover:∀f∈T,∀g∈T,f≠g → ((common P A f g).card:ℝ)≤L):
    (∑f∈T,((support P A f).card:ℝ))≤P.card+(T.card:ℝ)^2*L := by
  calc
    _ = ∑p∈P,∑f∈T,hit A p f := by
      simp only [support_sum]
      rw [sum_comm]
    _ ≤ ∑p∈P,(1+∑f∈T,∑g∈T,joint A p f g) := sum_le_sum (fun p _=>one_prime_incidence T A p)
    _ = P.card+∑f∈T,∑g∈T,∑p∈P,joint A p f g:=by
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
      congr 1
      rw [sum_comm]
      apply sum_congr rfl
      intro f _
      rw [sum_comm]
    _ ≤ P.card+∑f∈T,∑g∈T,L:=by
      apply add_le_add le_rfl
      apply sum_le_sum
      intro f hf
      apply sum_le_sum
      intro g hg
      by_cases he:f=g
      · simpa [joint,he] using hL
      · exact (joint_sum P A f g).trans (hover f hf g hg he)
    _ = _ := by simp only [sum_const,nsmul_eq_mul];ring

/-- If the overlaps of ceil(2/c) proposed reduced fractions are too small,
that many fractions cannot all hit a c fraction of the genuine pool. -/
theorem dense_table_card (P:Finset ℕ) (A:ℕ→ℤ) (T:Finset Fraction)
    {c L:ℝ} (hc:0<c) (hL:0≤L)
    (hdense:∀f∈T,c*(P.card:ℝ)≤(support P A f).card)
    (hover:∀f∈T,∀g∈T,f≠g→((common P A f g).card:ℝ)≤L)
    (hsmall:(⌈2/c⌉₊:ℝ)^2*L<(P.card:ℝ)):
    T.card<⌈2/c⌉₊ := by
  by_contra! h
  obtain ⟨U,hUT,hU⟩:=exists_subset_card_eq h
  have hcM:2≤(U.card:ℝ)*c:=by
    have h' := Nat.le_ceil (2/c)
    rw [←hU] at h'
    exact (div_le_iff₀ hc).mp h'
  have hlo:2*(P.card:ℝ)≤∑f∈U,((support P A f).card:ℝ):=by
    calc
      _ ≤ ((U.card:ℝ)*c)*(P.card:ℝ):=mul_le_mul_of_nonneg_right hcM (Nat.cast_nonneg _)
      _ = ∑f∈U,c*(P.card:ℝ):=by simp only [sum_const,nsmul_eq_mul];ring
      _ ≤ _:=sum_le_sum (fun f hf=>hdense f (hUT hf))
  have hh:=support_sum_le P A U L hL (fun f hf g hg hne=>hover f (hUT hf) g (hUT hg) hne)
  rw [hU] at hh
  linarith only [hlo,hh,hsmall]

/-- Exact finite table of all (1952) reduced fractions with the stipulated
density. The larger integer rectangle is merely an enumeration device;
the true real-table inequalities are explicitly filtered. -/
def originalTable (P:Finset ℕ) (A:ℕ→ℤ) (N D c:ℝ):Finset Fraction:=
  ((Finset.Icc (-⌈N⌉) ⌈N⌉).product (Finset.Icc 1 ⌈D⌉₊)).filter
    (fun f=>reduced f ∧ |(f.1:ℝ)|≤N ∧ (f.2:ℝ)≤D ∧ c*(P.card:ℝ)≤(support P A f).card)

theorem mem_originalTable (P:Finset ℕ) (A:ℕ→ℤ) (N D c:ℝ) (f:Fraction):
    f∈originalTable P A N D c ↔
      reduced f ∧ |(f.1:ℝ)|≤N ∧ (f.2:ℝ)≤D ∧ c*(P.card:ℝ)≤(support P A f).card := by
  constructor
  · exact fun h=>(mem_filter.mp h).2
  · intro h
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,h⟩
    · apply Finset.mem_Icc.mpr
      have ⟨hl,hu⟩:=abs_le.mp h.2.1
      have hce:N≤(⌈N⌉:ℝ):=Int.le_ceil _
      refine ⟨?_,?_⟩
      · exact_mod_cast (show -(⌈N⌉:ℝ)≤(f.1:ℝ) by linarith)
      · exact_mod_cast (show (f.1:ℝ)≤(⌈N⌉:ℝ) by linarith)
    · exact Finset.mem_Icc.mpr ⟨h.1.1,by exact_mod_cast h.2.2.1.trans (Nat.le_ceil D)⟩

theorem table_cross_bound {P:Finset ℕ} {A:ℕ→ℤ} {N D c:ℝ} {f g:Fraction}
    (_hN:0≤N) (hD:0≤D) (hf:f∈originalTable P A N D c) (hg:g∈originalTable P A N D c):
    ((cross f g).natAbs:ℝ)≤2*N*D := by
  have hf':= (mem_originalTable P A N D c f).mp hf
  have hg':= (mem_originalTable P A N D c g).mp hg
  rw [Nat.cast_natAbs,Int.cast_abs]
  unfold cross
  push_cast
  calc
    _ ≤ |(f.2:ℝ)*(g.1:ℝ)|+|(g.2:ℝ)*(f.1:ℝ)|:=abs_sub _ _
    _ ≤ D*N+D*N:=by
      simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg f.2 : 0≤(f.2:ℝ)),abs_of_nonneg (Nat.cast_nonneg g.2 : 0≤(g.2:ℝ))]
      exact add_le_add (mul_le_mul hf'.2.2.1 hg'.2.1 (abs_nonneg _) hD)
        (mul_le_mul hg'.2.2.1 hf'.2.1 (abs_nonneg _) hD)
    _ = _:=by ring

end
end DotJac20261227.Eq1952RationalTable
