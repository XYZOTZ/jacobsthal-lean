import DotJac20261227.DayThinTestingState231
import DotJac20261227.DayThinTestingLeaves230
import DotJac20261227.DayTestingRecurrenceCore231

open Finset Real JacobsthalQueue.ExactOuterTree
open scoped BigOperators
namespace DotJac20261227.DayThinObservables231
open DotJac20261227.DayThinRates230 DotJac20261227.DayThinActualRetention230
open DotJac20261227.DayThinTestingState231 DotJac20261227.DayThinTestingLeaves230
open DotJac20261227.DayOuter1893 DotJac20261227.DayOuterModel170
open DotJac20261227.Eq1907LongWeights
noncomputable section
open Classical

/-- Literal [0,J) source count, selected classes hit, retained small
classes avoided. Signed residues are arbitrary integers. -/
def zeroBase (J:ℕ) (sel low:Finset ℕ) (a:ℕ→ℤ):Finset ℕ :=
  (range J).filter (fun j => (∀ p∈sel,(p:ℤ)∣(j:ℤ)-a p) ∧
    ∀p∈low,¬(p:ℤ)∣(j:ℤ)-a p)

def zeroNode (J:ℕ) (sel low Q:Finset ℕ) (a:ℕ→ℤ):Finset ℕ :=
  (zeroBase J sel low a).filter (fun j=>∀p∈Q,¬(p:ℤ)∣(j:ℤ)-a p)

def shifted (a:ℕ→ℤ) : ℕ→ℤ := fun p=>a p+1

lemma base_mem_shift (J:ℕ) (sel low:Finset ℕ) (a:ℕ→ℤ) (j:ℕ):
    (j:ℤ)+1∈actualBase J sel low (shifted a) ↔ j∈zeroBase J sel low a := by
  have he (p:ℕ):(j:ℤ)+1-shifted a p=(j:ℤ)-a p:=by unfold shifted;ring
  simp only [actualBase,zeroBase,mem_filter,mem_Icc,mem_range,he]
  constructor
  · rintro ⟨⟨h1,h2⟩,hsel,hlow⟩
    exact ⟨by omega,hsel,hlow⟩
  · rintro ⟨h,hsel,hlow⟩
    exact ⟨⟨by omega,by omega⟩,hsel,hlow⟩

lemma node_mem_shift (J:ℕ) (sel low Q:Finset ℕ) (a:ℕ→ℤ) (j:ℕ):
    (j:ℤ)+1∈actualNode J sel low Q (shifted a) ↔ j∈zeroNode J sel low Q a := by
  have he (p:ℕ):(j:ℤ)+1-shifted a p=(j:ℤ)-a p:=by unfold shifted;ring
  simp only [actualNode,zeroNode,mem_filter,base_mem_shift,noHit,he]

/-- Exact shift of the source half-open integer interval, including all
low avoidance and selected hit constraints. No residue translation is
left implicit in the W/H test comparison. -/
theorem base_shift (J:ℕ) (sel low:Finset ℕ) (a:ℕ→ℤ) :
    base J sel low (shifted a)=(zeroBase J sel low a).card := by
  let f:ℕ→ℤ:=fun j=>(j:ℤ)+1
  have hset : actualBase J sel low (shifted a)=(zeroBase J sel low a).image f:=by
    ext n
    constructor
    · intro hn
      have hn1:1≤n:=(mem_Icc.mp (mem_filter.mp hn).1).1
      let j:ℕ:=(n-1).toNat
      have hj:(j:ℤ)=n-1:=Int.toNat_of_nonneg (by omega)
      have he:f j=n:=by unfold f;omega
      refine mem_image.mpr ⟨j,(base_mem_shift J sel low a j).mp ?_,he⟩
      change f j ∈ actualBase J sel low (shifted a)
      rwa [he]
    · intro hn
      obtain ⟨j,hj,rfl⟩:=mem_image.mp hn
      exact (base_mem_shift J sel low a j).mpr hj
  have hinj:Function.Injective f:=by intro i j h;unfold f at h;omega
  unfold base
  rw [hset,card_image_of_injective _ hinj]

theorem node_shift (J:ℕ) (sel low Q:Finset ℕ) (a:ℕ→ℤ) :
    node J sel low Q (shifted a)=(zeroNode J sel low Q a).card := by
  let f:ℕ→ℤ:=fun j=>(j:ℤ)+1
  have hset : actualNode J sel low Q (shifted a)=(zeroNode J sel low Q a).image f:=by
    ext n
    constructor
    · intro hn
      have hn1:1≤n:=(mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
      let j:ℕ:=(n-1).toNat
      have hj:(j:ℤ)=n-1:=Int.toNat_of_nonneg (by omega)
      have he:f j=n:=by unfold f;omega
      refine mem_image.mpr ⟨j,(node_mem_shift J sel low Q a j).mp ?_,he⟩
      change f j ∈ actualNode J sel low Q (shifted a)
      rwa [he]
    · intro hn
      obtain ⟨j,hj,rfl⟩:=mem_image.mp hn
      exact (node_mem_shift J sel low Q a j).mpr hj
  have hinj:Function.Injective f:=by intro i j h;unfold f at h;omega
  unfold node
  rw [hset,card_image_of_injective _ hinj]

def mCount (J:ℕ) (w:ℝ) (a:ℕ→ℤ) (I:List ℕ):ℝ:=
  (zeroBase J I.toFinset (cutoffLow w) a).card

def sCount (J:ℕ) (w δ:ℝ) (a:ℕ→ℤ) (I:List ℕ):ℝ:=
  (zeroNode J I.toFinset (cutoffLow w) (available w δ I) a).card

def ΔWeight (w:ℝ) (I:List ℕ):ℝ:=∏p∈I.toFinset,Δ w p

def sPrime (w:ℝ) (G:Finset (List ℕ)):ℝ:=∑I∈G,ΔWeight w I*pathWeight I

def Wobs (J:ℕ) (w:ℝ) (a:ℕ→ℤ) (G:Finset (List ℕ)):ℝ:=
  ∑I∈G,ΔWeight w I*mCount J w a I

def override (a:ℕ→ℤ) (t:ℕ) (b:ℤ) : ℕ→ℤ := fun p=>if p=t then b else a p

def Hobs (J:ℕ) (w:ℝ) (a:ℕ→ℤ) (G:Finset (List ℕ)) (t:ℕ) (b:ℤ):ℝ:=
  Δ w t*(∑I∈G,ΔWeight w I*(zeroBase J (insert t I.toFinset) ∅ (override a t b)).card)

/-- Identity between the actual reciprocal leaf weight and the actual
normalizing mass M/d. -/
theorem mass_from_pathWeight {w δ R lam:ℝ} {e₀:Bool} {I:List ℕ} {r b C:ℝ} {e:Bool}
    (path:ActualWalk w δ R lam e₀ I r b C e) (M:ℝ):
    mass M I.toFinset=M*pathWeight I := by
  rw [(walk_finset_fields path).2.2]
  unfold mass rawWeight
  simp only [div_eq_mul_inv, one_mul]
  rw [Finset.prod_inv_distrib]

/-- The real W-test error is literally the signed local base error
summed with the original selected-column Bernoulli multiplier. -/
theorem Wobs_error (J:ℕ) (w δ R lam M:ℝ) (e₀:Bool) (a:ℕ→ℤ)
    (G:Finset (List ℕ)) (hG:∀I∈G,∃ (r b C:ℝ) (e:Bool),ActualWalk w δ R lam e₀ I r b C e):
    (∑I∈G,ΔWeight w I*(base J I.toFinset (cutoffLow w) (shifted a)-mass M I.toFinset))=
      Wobs J w a G-M*sPrime w G := by
  simp only [mul_sub,sum_sub_distrib,Wobs,sPrime,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro I _
    rw [base_shift]
    rfl
  · apply sum_congr rfl
    intro I hI
    obtain ⟨r,b,C,e,hp⟩:=hG I hI
    rw [mass_from_pathWeight hp]
    ring

#print axioms base_shift
#print axioms node_shift
#print axioms mass_from_pathWeight
#print axioms Wobs_error
end
end DotJac20261227.DayThinObservables231
