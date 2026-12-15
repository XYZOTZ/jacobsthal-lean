import JacobsthalResearch.Paper
import JacobsthalResearch.GeneralResults

open Filter Real OAI.Erdos970 NumberTheoryLean FinitePathGeometry LargePrimeDeletion
open scoped Topology

namespace JacobsthalResearch.Paper
noncomputable section
attribute [local instance] Classical.propDecidable

def residue (A : ℕ → ℤ) (p : ℕ) := divisibilityResidue (-A p) p

theorem count_eq (Y : ℕ) (z : ℝ) (A : ℕ → ℤ) :
    N Y z A = Sieve.N Y z (residue A) := by
  unfold N Sieve.N
  congr 1
  ext n
  rw [Finset.mem_filter, Finset.mem_Icc, Sieve.mem_survivors,and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun p =>
    forall_congr' fun hp => forall_congr' fun _ => not_congr ?_
  rw [Int.modEq_iff_dvd, residue, ← divisibility_iff_modEq _ hp.pos,
    show A p - n = -(-A p + n) by ring,dvd_neg]

theorem V_eq (z : ℝ) : V z = Sieve.V z := (Sieve.V_eq z).symm

theorem K_eq (u : ℝ) : K u = coefficient u := rfl

theorem r_eq (u a : ℝ) (Y : ℕ) (z : ℝ) : r u a Y z = Sieve.r u a Y z := by
  unfold r Sieve.r w Sieve.w
  ring

def side (up : Bool) : Side := if up then .odd else .even

theorem side_flip (up : Bool) : side (!up) = (side up).flip := by cases up <;> rfl

theorem sigma_eq (up : Bool) : σ up = Sieve.σ (side up) := by cases up <;> rfl

/-- 以可用素数的数目作归纳，与按路径求和的多项式独立核对。 -/
theorem recurrence_eq [g : Gate] (v : ℝ) (up : Bool) (t : ℝ) (primes : Finset ℕ) :
    P g.u v up t primes = polynomial v primes (side up) t := by
  induction primes using Finset.strongInductionOn generalizing up t with
  | _ primes ih =>
    rw [P,refined_recurrence]
    congr 1
    conv_rhs => rw [← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro p _
    have hlt : (primes.filter fun q => q < p.val) ⊂ primes :=
      ⟨Finset.filter_subset _ _,fun h => lt_irrefl p.val (Finset.mem_filter.mp (h p.property)).2⟩
    rw [ih _ hlt,side_flip,div_eq_inv_mul]
    cases up <;> simp [side,refinedChild,x,ErdosPrimeInputs.HarmonicPrimeMeasure.primeExponent]

theorem root_eq (g : Gate) (up : Bool) (a : ℝ) (Y : ℕ) (z : ℝ) :
    root g.u up a Y z = Sieve.P g (side up) a Y z := by
  rw [root, r_eq, @recurrence_eq g]
  rfl

theorem f_eq (up : Bool) {t : ℝ} (hl : 1 < t) (hu : t < 3) :
    f up t = Sieve.model (side up) t := by
  cases up
  · exact (Sieve.model_even (show t ≤ 4 by linarith)).symm
  · exact (Sieve.model_odd (zero_lt_one.trans hl) hu.le).symm

theorem phi_eq (up : Bool) {t : ℝ} (hl : 1 < t) (hu : t < 3) :
    φ up t = weight (side up) t := by
  have he : f up =ᶠ[𝓝 t] Sieve.model (side up) := by
    filter_upwards [lt_mem_nhds hl,gt_mem_nhds hu] with x hx hx' using f_eq up hx hx'
  have ht := zero_lt_one.trans hl
  rw [φ,he.deriv_eq,(Sieve.model_deriv _ hl).deriv,Sieve.modelD,sigma_eq]
  field_simp
  linear_combination weight (side up) t * Sieve.σ_sq (side up)

/-- 对整数余数和独立定义的闭式，证明统一的双边筛法。 -/
theorem theorem199 : Theorem199 := by
  intro u hu hu' ε hε
  obtain ⟨δ,hδ,hh⟩ := Sieve.theorem199_uniform hu hu' hε
  obtain ⟨z₀,hz₀⟩ := eventually_atTop.mp hh
  refine ⟨min δ 1, max z₀ 2,lt_min hδ zero_lt_one,
    lt_of_lt_of_le (by norm_num) (le_max_right _ _),?_⟩
  intro z hz Y hy A
  obtain ⟨hl,hr⟩ := lt_min_iff.mp hy
  obtain ⟨hs,hs'⟩ := abs_lt.mp hr
  have ht := hz₀ z ((le_max_left _ _).trans hz) Y hl (residue A)
  have hf : LinearSieveFunctions.F BuchstabBridge.sieveA (s Y z) = F (s Y z) :=
    (f_eq true (show 1 < s Y z by linarith) (by linarith)).symm
  change Sieve.V z * f₀ (s Y z) + (K u-ε)*Sieve.rate z ≤ _ ∧
    _ ≤ Sieve.V z * LinearSieveFunctions.F BuchstabBridge.sieveA (s Y z) -
      (K u-ε)*Sieve.rate z/2 at ht
  rw [hf, Sieve.rate] at ht
  rw [V_eq,count_eq]
  constructor
  · rw [mul_div_assoc]; exact ht.1
  · convert ht.2 using 1
    rw [mul_comm 2 ((log z)^2),← div_div, mul_div_assoc (K u-ε)]

theorem lemma200 : Lemma200 := by
  intro u hu hu' up a ha ha' Z Y hz hy
  let g : Gate := ⟨u,hu,hu'⟩
  change Tendsto (fun n => Sieve.s (Y n) (Z n)) atTop (𝓝 2) at hy
  have hi := Sieve.all_sequences hz hy
    (fun z y => 1 < Sieve.r g.u a y z / Sieve.B z ∧ Sieve.r g.u a y z / Sieve.B z < 3)
    (fun _ h => (Sieve.ratio_limit h g.u a).eventually
      (Ioo_mem_nhds (show (1:ℝ)<2 by norm_num) (show (2:ℝ)<3 by norm_num)))
  constructor
  · apply (Sieve.lemma200 g (side up) ha ha' hz hy).1.congr'
    filter_upwards [hi] with n h
    change _ = B (Z n)^2 * error g.u up a (Y n) (Z n)
    unfold error
    dsimp only
    rw [root_eq,r_eq,V_eq,V_eq,show B = Sieve.B from rfl,f_eq up h.1 h.2,phi_eq up h.1 h.2,sigma_eq]
    rfl
  · refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [Sieve.reference_order g (side up) ha (by linarith [g.h₂]) hz hy] with n h
    apply le_iInf
    intro A
    apply EReal.coe_nonneg.mpr
    rw [count_eq, V_eq, sigma_eq, show u = g.u from rfl, root_eq]
    exact h (residue A)

end
end JacobsthalResearch.Paper
