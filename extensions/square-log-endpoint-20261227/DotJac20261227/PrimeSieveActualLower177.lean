import DotJac20261227.PrimeAPIntersection177
import DotJac20261227.BonferroniBudget177

namespace DotJac20261227.PrimeSieveActualLower177
open Finset Filter
open scoped BigOperators Topology Classical
open Bonferroni177 BonferroniBudget177 PrimeAPIntersection177
noncomputable section

def unitHitDensity (t : ℕ) : ℝ := ((t:ℝ)-1)⁻¹

theorem local_density_bounds {p : ℕ} (hp : p.Prime) :
    0<unitHitDensity p ∧ unitHitDensity p≤1 := by
  have h2 : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  unfold unitHitDensity
  constructor
  · exact inv_pos.mpr (by linarith)
  · rw [←one_div]
    exact div_le_one_of_le₀ (by linarith) (by linarith)

/-- Uniform true real-endpoint prime lower sieve over one actual permitted
base unit class, from the now-proved Eq1963.
Degree 2*r+1 may grow with w; the hypotheses expose precisely the
CRT-intersection modulus scale still to be discharged from §177.3. -/
theorem prime_lower_growing {α₂ α₃ C A : ℝ}
    (hα : α₂<α₃) (hα₃ : 0<α₃) (hC : 0<C) (hA : 0<A) :
    ∀ᶠ w : ℝ in atTop, ∀ (S : Finset ℕ) (Q b : ℕ) (a : ℕ→ℕ)
      (X h : ℝ) (r : ℕ) (T : ℝ),
      (∀ t∈S,t.Prime) → 0<Q → (∀ t∈S,Q.Coprime t) →
      b.Coprime Q → (∀ t∈S,(a t).Coprime t) →
      1≤X → 0<h → h≤X → 0<T →
      Real.log w*w^α₃≤Real.log X → Real.log X≤2*w →
      (∀ D∈S.powerset, D.card≤2*r+1 →
        Real.log ((jointMod Q D:ℝ)*X/h)≤C*Real.log w*w^α₂) →
      let L := h/(Q.totient:ℝ)
      L*(∏ t∈S,(1-unitHitDensity t)) -
        (w^(-A)*L*(∏ t∈S,(1+unitHitDensity t)) +
          L*(Real.exp (T*∑ t∈S,unitHitDensity t)/T^(2*r+1))) ≤
        survivingMass S (primeSample X h Q b) (fun p ↦ Real.log p)
          (forbiddenEvent a) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),uniform_actual_intersection hα hα₃ hC hA]
    with w hw hAP
  intro S Q b a X h r T hS hQ hc hb ha hX hh hhX hT hlow hhigh hscale
  let L := h/(Q.totient:ℝ)
  have hL : 0<L := div_pos hh (by exact_mod_cast (Nat.totient_pos.mpr hQ))
  have hβ : ∀ t∈S,0≤unitHitDensity t ∧ unitHitDensity t≤1 :=
    fun t ht ↦ ⟨(local_density_bounds (hS t ht)).1.le,(local_density_bounds (hS t ht)).2⟩
  have hμ : ∀ p∈primeSample X h Q b,0≤Real.log (p:ℝ) := by
    intro p hp
    have hprime := (mem_filter.mp hp).2.2.1
    exact Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
  apply actual_lower_tilt S (primeSample X h Q b) (fun p ↦ Real.log p)
    (forbiddenEvent a) hμ unitHitDensity L (w^(-A)) hL.le
    (Real.rpow_nonneg (by linarith) _) hβ r T hT
  intro D hD hcard
  have hDS := mem_powerset.mp hD
  have hDprime : ∀ t∈D,t.Prime := fun t ht ↦ hS t (hDS ht)
  have hErr := hAP D Q b a X h hDprime hQ (fun t ht ↦ hc t (hDS ht))
    hb (fun t ht ↦ ha t (hDS ht)) hX hh hhX hlow hhigh (hscale D hD hcard)
  change |intersectionMass (primeSample X h Q b) (fun p ↦ Real.log p)
      (forbiddenEvent a) D/(L*(∏ t∈D,unitHitDensity t))-1|≤w^(-A) at hErr
  let M := L*(∏ t∈D,unitHitDensity t)
  have hM : 0<M := mul_pos hL (prod_pos (fun t ht ↦ (local_density_bounds (hDprime t ht)).1))
  let N := intersectionMass (primeSample X h Q b) (fun p ↦ Real.log p) (forbiddenEvent a) D
  change |N/M-1|≤w^(-A) at hErr
  rw [show N/M-1=(N-M)/M by field_simp [hM.ne'],abs_div,abs_of_pos hM] at hErr
  have hbound := (div_le_iff₀ hM).mp hErr
  change |N-M|≤w^(-A)*L*(∏ t∈D,unitHitDensity t)
  simpa only [M,mul_assoc] using hbound

#print axioms local_density_bounds
#print axioms prime_lower_growing
end
end DotJac20261227.PrimeSieveActualLower177
