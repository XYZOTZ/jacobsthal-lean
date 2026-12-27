import DotJac20261227.DayStopPolicy177

open Finset Real
open scoped BigOperators
namespace DotJac20261227.CloudStopSwap177
open DotJac20261227.DaySourceGrid170 DotJac20261227.DayScheduledOuter170
open DotJac20261227.DayStopPolicy177 DotJac20261227.MorningStopTrace177
open DotJac20261227.DayGenuineRoot170 DotJac20261227.MorningEqualLogBins170
noncomputable section
open Classical

def swapMap (p t q:ℕ) : ℕ := if q=p then t else q

/-- The relevant shape invariants under honest replacement: actual order,
actual fixed bin index, and actual representative exponent. -/
structure MapShape (w δ:ℝ) (S:Finset ℕ) (φ:ℕ→ℕ) : Prop where
  inj : Set.InjOn φ ↑S
  order : ∀ p∈S,∀ q∈S, φ p < φ q ↔ p<q
  index : ∀ p∈S,idx w δ (φ p)=idx w δ p

theorem bin_lt_of_index {w δ:ℝ} (hstep:0 ≤ step w δ) {p q i j:ℕ}
    (hp:binMatches w δ p i) (hq:binMatches w δ q j) (hij:i<j) : p<q := by
  exact_mod_cast (hp.2.2.trans_lt ((edges_mono hstep (Nat.succ_le_of_lt hij)).trans_lt hq.2.1))

theorem bin_index_order {w δ:ℝ} (hstep:0 ≤ step w δ) {p q:ℕ}
    (hp:binMatches w δ p (idx w δ p)) (hq:binMatches w δ q (idx w δ q))
    (hne:idx w δ p ≠ idx w δ q) :
    p < q ↔ idx w δ p < idx w δ q := by
  constructor
  · intro h
    rcases lt_or_gt_of_ne hne with h1|h2
    · exact h1
    · exact (not_lt_of_ge h.le (bin_lt_of_index hstep hq hp h2)).elim
  · exact bin_lt_of_index hstep hp hq

theorem mapped_subset {w δ:ℝ} {S T:Finset ℕ} {φ:ℕ→ℕ}
    (h:MapShape w δ S φ) (hT:T⊆S) : MapShape w δ T φ := by
  exact ⟨h.inj.mono hT,fun p hp q hq=>h.order p (hT hp) q (hT hq),fun p hp=>h.index p (hT hp)⟩

theorem mapped_tag {w δ:ℝ} {S:Finset ℕ} {φ:ℕ→ℕ}
    (h:MapShape w δ S φ) {p:ℕ} (hp:p∈S) : tag w δ (φ p)=tag w δ p := by
  unfold tag
  rw [h.index p hp]

theorem mapped_param {w δ R₁ Γ:ℝ} {S Q Q':Finset ℕ} {φ:ℕ→ℕ}
    (h:MapShape w δ S φ) (e e':Bool) :
    param R₁ Γ (tag w δ) (S.image φ) Q' e'=param R₁ Γ (tag w δ) S Q e := by
  unfold param
  congr 1
  rw [Finset.sum_image h.inj]
  apply sum_congr rfl
  intro p hp
  rw [mapped_tag h hp]

/-- Actual same-grid-cell swap preserves the exact ordered shape of every
prefix of the terminating path (all selected bin labels are distinct). -/
theorem swap_shape {w δ:ℝ} {S all:Finset ℕ} {p t:ℕ}
    (hS:S⊆all) (_hp:p∈S) (ht:t∈all) (hindex:idx w δ t=idx w δ p)
    (hstep:0 ≤ step w δ) (hbin:∀ q∈all,binMatches w δ q (idx w δ q))
    (hinj:Set.InjOn (idx w δ) ↑S) : MapShape w δ S (swapMap p t) := by
  let φ:=swapMap p t
  have hφ (q:ℕ) (hq:q∈S) : φ q∈all := by
    by_cases h:q=p
    · simp [φ,swapMap,h,ht]
    · simp [φ,swapMap,h,hS hq]
  have hi (q:ℕ) (_hq:q∈S) : idx w δ (φ q)=idx w δ q := by
    by_cases h:q=p
    · simp [φ,swapMap,h,hindex]
    · simp [φ,swapMap,h]
  have horder (q:ℕ) (hq:q∈S) (r:ℕ) (hr:r∈S) : φ q<φ r ↔ q<r := by
    by_cases h:q=r
    · subst r
      simp
    · have hne:idx w δ q ≠ idx w δ r:=fun he=>h (hinj hq hr he)
      have hne':idx w δ (φ q) ≠ idx w δ (φ r):=by rwa [hi q hq,hi r hr]
      rw [bin_index_order hstep (hbin _ (hφ q hq)) (hbin _ (hφ r hr)) hne',
        hi q hq,hi r hr,←bin_index_order hstep (hbin q (hS hq)) (hbin r (hS hr)) hne]
  refine ⟨?_,horder,hi⟩
  intro q hq r hr he
  by_contra hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact (ne_of_lt ((horder q hq r hr).mpr h)) he
  · exact (ne_of_gt ((horder r hr q hq).mpr h)) he

/-- Both directions: the entire source stopping shape is preserved by an
order- and index-preserving injection of selected primes. -/
theorem sourceShape_image_iff (Y:ℕ) (lam z δ α₁ α₂:ℝ)
    (S:Finset ℕ) (φ:ℕ→ℕ) (hm:MapShape (log z) δ S φ) :
    sourceShape Y lam z δ α₁ α₂ (S.image φ) ↔ sourceShape Y lam z δ α₁ α₂ S := by
  let w:=log z
  let l:=tag w δ
  have hc:(S.image φ).card=S.card:=card_image_of_injOn hm.inj
  have hpar:=mapped_param (R₁:=initial Y lam z) (Γ:=1/w^10) (Q:=∅) (Q':=∅) hm true true
  have hi : Set.InjOn (idx w δ) ↑(S.image φ) ↔ Set.InjOn (idx w δ) ↑S := by
    constructor
    · intro h p hp q hq he
      apply hm.inj hp hq
      apply h (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
      rw [hm.index p hp,hm.index q hq,he]
    · intro h p hp q hq he
      obtain ⟨p',hp',rfl⟩:=mem_image.mp hp
      obtain ⟨q',hq',rfl⟩:=mem_image.mp hq
      congr 1
      apply h hp' hq'
      rwa [←hm.index p' hp',←hm.index q' hq']
  have hle (p:ℕ) (hp:p∈S) (q:ℕ) (hq:q∈S) : φ p ≤ φ q ↔ p ≤ q := by
    simpa only [not_lt] using not_congr (hm.order q hq p hp)
  unfold sourceShape
  dsimp only
  rw [hc,hi,hpar]
  constructor
  · rintro ⟨h1,h2,h3,P,hP,hmin,hlo,hhi,rlo,rhi⟩
    obtain ⟨P',hP',rfl⟩:=mem_image.mp hP
    refine ⟨h1,h2,h3,P',hP',?_,?_,?_,?_,?_⟩
    · intro q hq; exact (hle P' hP' q hq).mp (hmin _ (mem_image_of_mem φ hq))
    · simpa only [mapped_tag hm hP'] using hlo
    · simpa only [mapped_tag hm hP'] using hhi
    · simpa only [mapped_tag hm hP'] using rlo
    · simpa only [mapped_tag hm hP'] using rhi
  · rintro ⟨h1,h2,h3,P,hP,hmin,hlo,hhi,rlo,rhi⟩
    refine ⟨h1,h2,h3,φ P,mem_image_of_mem φ hP,?_,?_,?_,?_,?_⟩
    · intro q hq
      obtain ⟨q',hq',rfl⟩:=mem_image.mp hq
      exact (hle P hP q' hq').mpr (hmin q' hq')
    · simpa only [mapped_tag hm hP] using hlo
    · simpa only [mapped_tag hm hP] using hhi
    · simpa only [mapped_tag hm hP] using rlo
    · simpa only [mapped_tag hm hP] using rhi

/-- If the original first marked prime has the source's record f and all
selected primes agree with it, then replacing it by any conforming same-
record prime preserves the entire recordOK test on each actual prefix.
There is no assumed agreement with unrelated candidate fractions. -/
theorem swap_recordOK_prefix (rec:ℕ→Option Fraction) (A:ℕ→ℤ)
    {S T:Finset ℕ} {p t:ℕ} {f:Fraction}
    (hT:T⊆S) (hfirst:firstMarked rec A S p f)
    (hall:∀ q∈S,agrees A f q) (hrt:rec t=some f) (hat:agrees A f t)
    (horder:∀ q∈S,∀ r∈S,swapMap p t q<swapMap p t r ↔ q<r) :
    recordOK rec A (T.image (swapMap p t)) ↔ recordOK rec A T := by
  by_cases hp:p∈T
  · have hleft : recordOK rec A T := by
      refine ⟨p,f,⟨hp,hfirst.2.1,hfirst.2.2.1,?_⟩,fun q hq=>hall q (hT hq)⟩
      intro q hq hgt g
      exact hfirst.2.2.2 q (hT hq) hgt g
    have hright : recordOK rec A (T.image (swapMap p t)) := by
      refine ⟨t,f,⟨?_,hrt,hat,?_⟩,?_⟩
      · exact mem_image.mpr ⟨p,hp,by simp [swapMap]⟩
      · intro q hq hgt g
        obtain ⟨q',hq',rfl⟩:=mem_image.mp hq
        have hgt' : p<q' := (horder p hfirst.1 q' (hT hq')).mp
          (by simpa [swapMap] using hgt)
        simpa [swapMap,(ne_of_gt hgt')] using hfirst.2.2.2 q' (hT hq') hgt' g
      · intro q hq
        obtain ⟨q',hq',rfl⟩:=mem_image.mp hq
        by_cases he:q'=p
        · simp [swapMap,he,hat]
        · simpa [swapMap,he] using hall q' (hT hq')
    exact ⟨fun _=>hleft,fun _=>hright⟩
  · have he:T.image (swapMap p t)=T:=by
      calc
        _=T.image id:=image_congr (fun q hq=>by simp [swapMap,show q ≠ p from fun h=>hp (h ▸ hq)])
        _=T:=image_id
    rw [he]

/-- Actual sourceStop boolean is invariant on all prefixes under this
replacement, including earlier prefixes before encountering the record. -/
theorem swap_sourceStop (Y:ℕ) (lam z δ α₁ α₂ α₃:ℝ) (A:ℕ→ℤ)
    {S T Q Q':Finset ℕ} {p t:ℕ} {f:Fraction}
    (hT:T⊆S) (hfirst:firstMarked (primeRecord (log z) δ α₃ Y A) A S p f)
    (hall:∀ q∈S,agrees A f q) (ht:agrees A f t)
    (hidx:idx (log z) δ t=idx (log z) δ p)
    (hm:MapShape (log z) δ S (swapMap p t)) :
    sourceStop Y lam z δ α₁ α₂ α₃ A (T.image (swapMap p t)) Q' =
      sourceStop Y lam z δ α₁ α₂ α₃ A T Q := by
  have hrt : primeRecord (log z) δ α₃ Y A t=some f:=by
    unfold primeRecord
    rw [hidx]
    exact hfirst.2.1
  have hs := sourceShape_image_iff Y lam z δ α₁ α₂ T (swapMap p t) (mapped_subset hm hT)
  have hr := swap_recordOK_prefix _ A hT hfirst hall hrt ht hm.order
  by_cases h:sourceShape Y lam z δ α₁ α₂ T ∧ recordOK (primeRecord (log z) δ α₃ Y A) A T
  · have h' := (and_congr hs hr).mpr h
    simp [sourceStop,h,h']
  · have h' := mt (and_congr hs hr).mp h
    simp [sourceStop,h,h']

#print axioms swapMap
#print axioms MapShape
#print axioms bin_lt_of_index
#print axioms bin_index_order
#print axioms mapped_subset
#print axioms mapped_tag
#print axioms mapped_param
#print axioms swap_shape
#print axioms sourceShape_image_iff
#print axioms swap_recordOK_prefix
#print axioms swap_sourceStop

end
end DotJac20261227.CloudStopSwap177
