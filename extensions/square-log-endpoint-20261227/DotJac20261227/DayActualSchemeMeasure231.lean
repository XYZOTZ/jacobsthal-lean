import DotJac20261227.DayThinPassing231
import DotJac20261227.DayThinPrefixLaw231

open Finset Real
open scoped BigOperators
namespace DotJac20261227.DayActualSchemeMeasure231
open DotJac20261227.DayThinActualFamily231 DotJac20261227.DayThinPassing231
open DotJac20261227.DayThinPrefixLaw231
open DotJac20261227.DayBernoulli231
open DotJac20261227.Eq1946ActualSchemeFinite (testP Δ height)
noncomputable section
open Classical
set_option maxHeartbeats 1000000

def schemes (w δ:ℝ):Finset (LayerSample w):=(omega w δ).image (layerSample w δ)

def recover (w:ℝ) (L:LayerSample w):Selection w:=
    (univ:Finset (LayerIx w)).biUnion (fun i=> tagged i (L i))

def schemeProb (w δ:ℝ) (L:LayerSample w):ℝ:=probability w δ (recover w L)

lemma actual_probability_nonneg {w δ:ℝ} (hΔ:∀p∈ testP w δ,1 ≤ Δ w p):
    ∀S∈ omega w δ,0 ≤ probability w δ S:=by
  intro S hS
  apply weight_nonneg _ _ _ (mem_powerset.mp hS)
  intro a ha
  have hp:(a.2)∈ testP w δ:=(mem_product.mp ha).2
  exact ⟨inv_nonneg.mpr (zero_le_one.trans (hΔ _ hp)),inv_le_one_of_one_le₀ (hΔ _ hp)⟩

lemma prob_normalized (w δ:ℝ):∑S∈ omega w δ,probability w δ S=1:=DayBernoulli231.normalize ..

/-- A real scheme is not assigned an arbitrary mass: it reconstructs
its literal full Bernoulli sample uniquely. -/
theorem recover_sample {w δ:ℝ} {S:Selection w} (hS:S∈ omega w δ):
    recover w (layerSample w δ S)=S:=by
  have hs:=mem_powerset.mp hS
  ext a
  rw [recover,mem_biUnion]
  constructor
  · rintro ⟨i,_,ht⟩
    obtain ⟨hi,hp⟩:=mem_tagged.mp ht
    rcases a with ⟨j,p⟩
    dsimp only at hi hp
    subst j
    exact (mem_filter.mp hp).2
  · intro ha
    have hp:a.2∈ testP w δ:=(mem_product.mp (hs ha)).2
    exact ⟨a.1,mem_univ _,mem_tagged.mpr ⟨rfl,mem_filter.mpr ⟨hp,ha⟩⟩⟩

theorem recover_mem_omega {w δ:ℝ} {L:LayerSample w} (hL:L∈ schemes w δ) :
    recover w L∈ omega w δ := by
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hL
  rwa [recover_sample hS]

theorem layerSample_recover {w δ:ℝ} {L:LayerSample w} (hL:L∈ schemes w δ) :
    layerSample w δ (recover w L)=L := by
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hL
  rw [recover_sample hS]

/-- Exact pushforward of every observable, not merely the unit mass. -/
theorem scheme_expectation (w δ:ℝ) (f:LayerSample w → ℝ) :
    (∑ L∈ schemes w δ,schemeProb w δ L*f L) =
      ∑ S∈ omega w δ,probability w δ S*f (layerSample w δ S) := by
  unfold schemes
  have hi : Set.InjOn (layerSample w δ) {S:Selection w | S∈omega w δ} := by
    intro S hS T hT h
    exact (layerSample_inj w δ) hS hT h
  rw [sum_image hi]
  apply sum_congr rfl
  intro S hS
  rw [schemeProb,recover_sample hS]

/-- Literal finite selected coordinate sets and the actual layer scheme
population consumed by Lemma232 have exactly the same event mass. -/
theorem scheme_event_mass (w δ:ℝ) (B:LayerSample w → Prop):
    (∑L∈(schemes w δ).filter B,schemeProb w δ L)=
      ∑S∈(omega w δ).filter (fun S=> B (layerSample w δ S)),probability w δ S:=by
  have he := scheme_expectation w δ (fun L => if B L then (1:ℝ) else 0)
  simp only [mul_ite,mul_one,mul_zero,←sum_filter] at he
  exact he

theorem schemeProb_nonneg {w δ:ℝ} (hΔ:∀p∈ testP w δ,1 ≤ Δ w p):
    ∀L∈ schemes w δ,0 ≤ schemeProb w δ L:=by
  intro L hL
  obtain ⟨S,hS,rfl⟩:=mem_image.mp hL
  rw [schemeProb,recover_sample hS]
  exact actual_probability_nonneg hΔ S hS

theorem schemeProb_normalized (w δ:ℝ):∑L∈ schemes w δ,schemeProb w δ L=1:=by
  have hh := scheme_expectation w δ (fun _ => (1:ℝ))
  simp only [mul_one] at hh
  exact hh.trans (prob_normalized w δ)

end
end DotJac20261227.DayActualSchemeMeasure231
