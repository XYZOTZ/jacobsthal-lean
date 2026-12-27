import DotJac20261227.DayStopPolicy177

open Finset
open scoped BigOperators
namespace DotJac20261227.CloudRecordProbability177
open DotJac20261227.MorningStopTrace177 DotJac20261227.MorningStopCertifiedPath177
noncomputable section
open Classical
set_option maxHeartbeats 2000000

def pmass (B:Finset ℕ):ℝ:=∑ p∈B,1/(p:ℝ)
def conform (B:Finset ℕ) (A:ℕ→ℤ) (f:Fraction):Finset ℕ:=B.filter (agrees A f)
def conformBoth (B:Finset ℕ) (A:ℕ→ℤ) (f g:Fraction):Finset ℕ:=
  B.filter (fun p=>agrees A f p ∧ agrees A g p)

theorem pmass_nonneg (B:Finset ℕ):0≤pmass B:=sum_nonneg (fun p _=>by positivity)
theorem pmass_mono {B C:Finset ℕ} (h:B⊆C):pmass B≤pmass C:=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _=>by positivity)

/-- On a true narrow cell where p∈[x,1.001x], a 94% cardinal
bound implies the rigorous reciprocal-weight bound .941. -/
theorem narrow_weight_941 {B C:Finset ℕ} (hC:C⊆B) {x:ℝ} (hx:0<x)
    (hcell:∀ p∈B,x≤(p:ℝ) ∧ (p:ℝ)≤(1001/1000:ℝ)*x)
    (hcard:(C.card:ℝ)≤(94/100:ℝ)*B.card) :
    pmass C≤(941/1000:ℝ)*pmass B := by
  have hc:pmass C≤(C.card:ℝ)/x:=by
    calc
      _≤∑ p∈C,1/x:=sum_le_sum (fun p hp=>one_div_le_one_div_of_le hx (hcell p (hC hp)).1)
      _=_:=by simp [div_eq_mul_inv]
  have hx' : 0<(1001/1000:ℝ)*x:=by positivity
  have hb:(B.card:ℝ)/((1001/1000:ℝ)*x)≤pmass B:=by
    calc
      _=∑ p∈B,1/((1001/1000:ℝ)*x):=by simp [div_eq_mul_inv]
      _≤_:=sum_le_sum (fun p hp=>one_div_le_one_div_of_le (hx.trans_le (hcell p hp).1) (hcell p hp).2)
  have h:=div_le_div_of_nonneg_right hcard hx.le
  have h12:(94/100:ℝ)*(B.card:ℝ)/x≤(941/1000:ℝ)*((B.card:ℝ)/((1001/1000:ℝ)*x)):=by
    have he:(941/1000:ℝ)*((B.card:ℝ)/((1001/1000:ℝ)*x))=(941/1001:ℝ)*(B.card:ℝ)/x:=by
      field_simp [hx.ne']
    rw [he]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)) hx.le
  exact hc.trans (h.trans (h12.trans (mul_le_mul_of_nonneg_left hb (by norm_num))))

/-- A segment cannot store a different qualifying record at ≥94% while
another qualifying fraction also has ≥94%, when their true intersection
is <88%. Hence an unstored qualifying candidate satisfies the actual
cardinality test bound rather than an assumed probability. -/
theorem unstored_card (seg:ℕ→Finset ℕ) (A:ℕ→ℤ) (allowed:ℕ→Fraction→Prop)
    (i:ℕ) (f:Fraction) (hAllowed:allowed i f)
    (hnone:buildRecords seg A allowed i ≠ some f)
    (hcross:∀ g,allowed i g → g≠f →
      ((conformBoth (seg i) A f g).card:ℝ)<(88/100:ℝ)*(seg i).card) :
    ((conform (seg i) A f).card:ℝ)≤(94/100:ℝ)*(seg i).card := by
  by_contra! hf
  have hgood:(94/100:ℝ)*((seg i).card:ℝ)≤(((seg i).filter (agrees A f)).card:ℝ):=hf.le
  have he:∃ g,allowed i g ∧ (94/100:ℝ)*((seg i).card:ℝ)≤(((seg i).filter (agrees A g)).card:ℝ):=⟨f,hAllowed,hgood⟩
  let g:=Classical.choose he
  have hrec:buildRecords seg A allowed i=some g:=by unfold buildRecords;rw [dite_eq_left he]
  have hneq:g≠f:=fun h=>hnone (hrec.trans (congrArg some h))
  obtain ⟨hga,hg⟩:=buildRecords_sound hrec
  let F:=conform (seg i) A f
  let G:=conform (seg i) A g
  have hInter:F∩G=conformBoth (seg i) A f g:=by
    ext p
    simp only [F,G,conform,conformBoth,mem_inter,mem_filter]
    tauto
  have hUnion:F∪G⊆seg i:=union_subset (filter_subset ..) (filter_subset ..)
  have hcard:=Finset.card_union_add_card_inter F G
  have hcard':((F∪G).card:ℝ)+((F∩G).card:ℝ)=(F.card:ℝ)+(G.card:ℝ):=by exact_mod_cast hcard
  have hr:=hcross g hga hneq
  rw [←hInter] at hr
  have hu:((F∪G).card:ℝ)≤((seg i).card:ℝ):=by exact_mod_cast card_le_card hUnion
  change (94/100:ℝ)*(seg i).card < (F.card:ℝ) at hf
  change (94/100:ℝ)*(seg i).card ≤ (G.card:ℝ) at hg
  linarith only [hcard',hu,hr,hf,hg]

def tupleWeight {ι:Type*} [Fintype ι] (f:ι→ℕ):ℝ:=∏ j,1/(f j:ℝ)

theorem tupleWeight_nonneg {ι:Type*} [Fintype ι] (f:ι→ℕ):0≤tupleWeight f:=
  prod_nonneg fun _ _=>by positivity

/-- Exact independent reciprocal prime weight on a finite product of
true segment populations. -/
theorem box_mass {ι:Type*} [DecidableEq ι] [Fintype ι] (B:ι→Finset ℕ) :
    (∑ f∈Fintype.piFinset B,tupleWeight f)=∏ i,pmass (B i):=by
  unfold tupleWeight pmass
  exact (Finset.prod_univ_sum B (fun _ p=>1/(p:ℝ))).symm

/-- Restriction of every coordinate gives exactly the product of its
restricted weights. There is no assumption of stochastic independence
of unrelated residues: it is the actual product-set weighted identity. -/
theorem restricted_box_mass {ι:Type*} [DecidableEq ι] [Fintype ι] (B C:ι→Finset ℕ)
    (hCB:∀ i,C i⊆B i) :
    let H:=(Fintype.piFinset B).filter (fun f=>∀ i,f i∈C i)
    (∑ f∈H,tupleWeight f)=∏ i,pmass (C i) := by
  dsimp only
  have hset:(Fintype.piFinset B).filter (fun f=>∀ i,f i∈C i)=Fintype.piFinset C:=by
    ext f
    simp only [mem_filter,Fintype.mem_piFinset]
    exact ⟨fun h=>h.2,fun h=>⟨fun i=>hCB i (h i),h⟩⟩
  rw [hset,box_mass]

theorem box_small_mass {n:ℕ} (C B:Fin n→Finset ℕ) {ρ:ℝ} (hρ:0≤ρ)
    (h:∀ j,pmass (C j)≤ρ*pmass (B j)) :
    (∑ f∈Fintype.piFinset C,tupleWeight f)≤ρ^n*(∏ j,pmass (B j)) := by
  calc
    _=∏ j,pmass (C j):=box_mass C
    _≤∏ j:Fin n,ρ*pmass (B j):=by
      have H (s:Finset (Fin n)):(∏ j∈s,pmass (C j))≤∏ j∈s,ρ*pmass (B j):=by
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hj ih =>
          rw [prod_insert hj,prod_insert hj]
          exact mul_le_mul (h j) ih (prod_nonneg fun i _=>pmass_nonneg _) (mul_nonneg hρ (pmass_nonneg _))
      exact H univ
    _=_:=by simp [prod_mul_distrib]

/-- The first selected big segment has ambiguous candidates exactly on
the cross-fraction overlap population. -/
def ambiguous (B:Finset ℕ) (A:ℕ→ℤ) (T:Finset Fraction):Finset ℕ:=
  B.filter (fun p=>∃ f∈T,∃ g∈T,f≠g ∧ agrees A f p ∧ agrees A g p)

theorem nonambiguous_unique {B:Finset ℕ} {A:ℕ→ℤ} {T:Finset Fraction}
    {p:ℕ} (hp:p∈B) (hnot:p∉ambiguous B A T) {f g:Fraction}
    (hf:f∈T) (hg:g∈T) (haf:agrees A f p) (hag:agrees A g p) : f=g := by
  by_contra h
  exact hnot (mem_filter.mpr ⟨hp,f,hf,g,hg,h,haf,hag⟩)

/-- The weighted union of all pairwise common-agreement sets is bounded
by the sum of their true masses. No distinctness of the intersections
is claimed or required. -/
theorem ambiguous_mass_bound (B:Finset ℕ) (A:ℕ→ℤ) (T:Finset Fraction)
    {η:ℝ} (hη:0≤η)
    (hcross:∀ f∈T,∀ g∈T,f≠g → pmass (conformBoth B A f g)≤η*pmass B) :
    pmass (ambiguous B A T)≤(T.card:ℝ)^2*η*pmass B := by
  let C:=fun f g=>if f=g then ∅ else conformBoth B A f g
  have hEq (f g:Fraction):pmass (C f g)=∑ p∈B,
      if f≠g ∧ agrees A f p ∧ agrees A g p then 1/(p:ℝ) else 0:=by
    by_cases h:f=g
    · simp [C,h,pmass]
    · simp [C,h,pmass,conformBoth,sum_filter]
  have hSum:(pmass (ambiguous B A T))≤∑ f∈T,∑ g∈T,pmass (C f g):=by
    simp_rw [hEq]
    unfold pmass ambiguous
    rw [sum_filter]
    calc
      _≤∑ p∈B,∑ f∈T,∑ g∈T,if f≠g ∧ agrees A f p ∧ agrees A g p then 1/(p:ℝ) else 0:=by
        apply sum_le_sum
        intro p hp
        by_cases h:∃ f∈T,∃ g∈T,f≠g ∧ agrees A f p ∧ agrees A g p
        · rw [ite_eq_left h]
          obtain ⟨f,hf,g,hg,hfg,haf,hag⟩:=h
          have hleft := single_le_sum (s:=T) (f:=fun q=>if f≠q ∧ agrees A f p ∧ agrees A q p then 1/(p:ℝ) else 0)
            (fun _ _=>by positivity) hg
          rw [ite_eq_left ⟨hfg,haf,hag⟩] at hleft
          exact hleft.trans (single_le_sum (s:=T)
            (f:=fun r=>∑ q∈T,if r≠q ∧ agrees A r p ∧ agrees A q p then 1/(p:ℝ) else 0)
            (fun _ _=>sum_nonneg fun _ _=>by positivity) hf)
        · rw [ite_eq_right h]
          exact sum_nonneg fun _ _=>sum_nonneg fun _ _=>by positivity
      _=_:=by
        rw [sum_comm]
        apply sum_congr rfl
        intro f hf
        rw [sum_comm]
  calc
    _≤_:=hSum
    _≤∑ f∈T,∑ g∈T,η*pmass B:=by
      apply sum_le_sum
      intro f hf
      apply sum_le_sum
      intro g hg
      by_cases he:f=g
      · simpa only [C,ite_eq_left he,pmass,sum_empty] using mul_nonneg hη (pmass_nonneg B)
      · simpa only [C,ite_eq_right he] using hcross f hf g hg he
    _=_:=by simp;ring


/-- Suffix of the big-segment list, conditional on the literal first
chosen prime p. This is the candidate-not-recorded event of §177.4. -/
def noRecordTail {n:ℕ} (B:Fin n→Finset ℕ) (A:ℕ→ℤ) (T:Finset Fraction)
    (records:Fin n→Option Fraction) (p:ℕ):Finset (Fin n→ℕ):=
  (Fintype.piFinset B).filter (fun q=>∃ f∈T,agrees A f p ∧
    ∀ j,records j≠some f ∧ agrees A f (q j))

/-- Once the first big prime is not an overlap, the original finite
product of prime choices pays a factor ρ at every subsequent big cell.
No factor |T| is introduced in this part. -/
theorem conditional_noRecord_tail {n:ℕ} (B₀:Finset ℕ) (B:Fin n→Finset ℕ)
    (A:ℕ→ℤ) (T:Finset Fraction) (records:Fin n→Option Fraction)
    {p:ℕ} {ρ:ℝ} (hρ:0≤ρ) (hp:p∈B₀) (hn:p∉ambiguous B₀ A T)
    (hmiss:∀ f∈T,∀ j,records j≠some f → pmass (conform (B j) A f)≤ρ*pmass (B j)) :
    (∑ q∈noRecordTail B A T records p,tupleWeight q)≤ρ^n*(∏ j,pmass (B j)) := by
  by_cases h:∃ f∈T,agrees A f p
  · obtain ⟨f,hf,hfp⟩:=h
    let C:=fun j=>if records j=some f then ∅ else conform (B j) A f
    have hsub:noRecordTail B A T records p⊆Fintype.piFinset C:=by
      intro q hq
      obtain ⟨hqB,g,hg,hgp,hall⟩:=mem_filter.mp hq
      have hgf:=nonambiguous_unique hp hn hg hf hgp hfp
      subst g
      apply Fintype.mem_piFinset.mpr
      intro j
      have hnoj:records j≠some f:=(hall j).1
      simp only [C,ite_eq_right hnoj]
      exact mem_filter.mpr ⟨Fintype.mem_piFinset.mp hqB j,(hall j).2⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun q _ _=>tupleWeight_nonneg q)).trans
      (box_small_mass C B hρ ?_)
    intro j
    by_cases hj:records j=some f
    · simpa only [C,ite_eq_left hj,pmass,sum_empty] using mul_nonneg hρ (pmass_nonneg (B j))
    · simpa only [C,ite_eq_right hj] using hmiss f hf j hj
  · have he:noRecordTail B A T records p=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨_,f,hf,hp,_⟩:=mem_filter.mp hq
      exact h ⟨f,hf,hp⟩
    rw [he,sum_empty]
    exact mul_nonneg (pow_nonneg hρ _) (prod_nonneg fun j _=>pmass_nonneg (B j))

/-- Exact total event bound, first prime included. Ambiguous initial
choices pay η; every other first-prime fiber pays the geometric factor.
This is the original reason no w^67 loss accompanies 0.941^n. -/
theorem noRecord_total_bound {n:ℕ} (B₀:Finset ℕ) (B:Fin n→Finset ℕ)
    (A:ℕ→ℤ) (T:Finset Fraction) (records:Fin n→Option Fraction)
    {ρ η:ℝ} (hρ:0≤ρ) (_hη:0≤η)
    (hbad:pmass (ambiguous B₀ A T)≤η*pmass B₀)
    (hmiss:∀ f∈T,∀ j,records j≠some f → pmass (conform (B j) A f)≤ρ*pmass (B j)) :
    (∑ p∈B₀,(1/(p:ℝ))*(∑ q∈noRecordTail B A T records p,tupleWeight q))
      ≤(η+ρ^n)*pmass B₀*(∏ j,pmass (B j)) := by
  let I:=ambiguous B₀ A T
  let W:=∏ j,pmass (B j)
  have hW:0≤W:=prod_nonneg fun j _=>pmass_nonneg (B j)
  have hPoint (p:ℕ)(hp:p∈B₀):
      (∑ q∈noRecordTail B A T records p,tupleWeight q)≤
        (if p∈I then W else 0)+ρ^n*W := by
    by_cases hb:p∈I
    · rw [ite_eq_left hb]
      have hsub:noRecordTail B A T records p⊆Fintype.piFinset B:=filter_subset _ _
      have ht:=sum_le_sum_of_subset_of_nonneg hsub (fun q _ _=>tupleWeight_nonneg q)
      have ht' : (∑ q∈noRecordTail B A T records p,tupleWeight q)≤W:=ht.trans_eq (box_mass B)
      exact ht'.trans (le_add_of_nonneg_right (mul_nonneg (pow_nonneg hρ _) hW))
    · rw [ite_eq_right hb,zero_add]
      exact conditional_noRecord_tail B₀ B A T records hρ hp hb hmiss
  calc
    _≤∑ p∈B₀,(1/(p:ℝ))*((if p∈I then W else 0)+ρ^n*W):=
      sum_le_sum (fun p hp=>mul_le_mul_of_nonneg_left (hPoint p hp) (by positivity))
    _=pmass I*W+pmass B₀*(ρ^n*W):=by
      simp_rw [mul_add,mul_ite,mul_zero]
      rw [sum_add_distrib,←sum_filter,←sum_mul,←sum_mul]
      have hI:B₀.filter (·∈I)=I:=filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset ..))
      rw [hI]
      rfl
    _≤(η+ρ^n)*pmass B₀*W:=by
      nlinarith only [mul_le_mul_of_nonneg_right hbad hW]

#print axioms narrow_weight_941
#print axioms unstored_card
#print axioms box_mass
#print axioms restricted_box_mass
#print axioms box_small_mass
#print axioms nonambiguous_unique
#print axioms ambiguous_mass_bound
#print axioms conditional_noRecord_tail
#print axioms noRecord_total_bound
end
end DotJac20261227.CloudRecordProbability177
