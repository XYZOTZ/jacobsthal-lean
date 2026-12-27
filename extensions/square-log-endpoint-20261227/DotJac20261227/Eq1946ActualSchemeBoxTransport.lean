import OAI.NumberTheory.Jacobsthal.Sieve.IntervalBoundingSieve
import DotJac20261227.Eq1949CofactorProducts
import DotJac20261227.Eq1911AllTerminal

/-! §177.4 finite box transport. A designated coordinate p and the product
q of every other coordinate are exact genuine independent box choices.
Full box reciprocal mass is exactly the terminal-product mass (not just a
one-sided image bound). A subset of genuine bad pairs per box therefore
transports the same small relative rate back to original denominator mass,
with at most the number of chosen positions as an explicit factor. -/
namespace DotJac20261227.Eq1946ActualSchemeBoxTransport
open Finset
open DotJac20261227.Eq1908OriginalGrid DotJac20261227.Eq1916OriginalLabels
open DotJac20261227.Eq1949CofactorProducts DotJac20261227.Eq1908SelectedCells
open DotJac20261227.Eq1911AllTerminal DotJac20261227.DayProductTraceMass170
open OAI.Erdos970.NumberTheoryLean
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 6500000

def designatedBin {w D : ℝ} {n : ℕ} (u : Word w D n) (j : Fin n) : Finset ℕ :=
  actualBin w (repr u j) (upper w D (u j))
def restProduct {n : ℕ} (f : Fin n → ℕ) (j : Fin n) : ℕ := ∏i∈(univ : Finset (Fin n)).erase j,f i
def cofactorAt {w D : ℝ} {n : ℕ} (u : Word w D n) (j : Fin n) : Finset ℕ :=
  (cofactorTuples u).image (fun f=>restProduct f j)
def boxPairs {w D : ℝ} {n : ℕ} (u : Word w D n) (j : Fin n) : Finset (ℕ×ℕ) :=
  (designatedBin u j) ×ˢ (cofactorAt u j)
def splitTuple {n : ℕ} (j : Fin n) (f : Fin n → ℕ) : ℕ×ℕ := (f j,restProduct f j)
def pairWeight (pq : ℕ×ℕ) : ℝ := 1/((pq.1*pq.2:ℕ):ℝ)
def tupleWeight {n : ℕ} (f : Fin n → ℕ) : ℝ := 1/((∏i,f i:ℕ):ℝ)

theorem split_product {n : ℕ} (j : Fin n) (f : Fin n → ℕ) :
    (∏i,f i)=(splitTuple j f).1*(splitTuple j f).2 := by
  unfold splitTuple restProduct
  exact (Finset.mul_prod_erase univ f (mem_univ j)).symm

/-- The split image is exactly the Cartesian product of the designated
prime cell and the cofactor choices. In particular no relation of true
stopping between labels is erroneously imposed on the full box. -/
theorem split_image_exact {w D : ℝ} {n : ℕ} (u : Word w D n) (j : Fin n) :
    (cofactorTuples u).image (splitTuple j)=boxPairs u j := by
  ext pq
  rw [mem_image,boxPairs,mem_product]
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨Fintype.mem_piFinset.mp hf j,mem_image.mpr ⟨f,hf,rfl⟩⟩
  · rintro ⟨hp,hq⟩
    obtain ⟨g,hg,he⟩ := mem_image.mp hq
    let f:=Function.update g j pq.1
    have hf : f∈cofactorTuples u := by
      apply Fintype.mem_piFinset.mpr
      intro i
      by_cases hi:i=j
      · subst i
        simpa [f,designatedBin] using hp
      · simpa [f,Function.update_of_ne hi] using Fintype.mem_piFinset.mp hg i
    refine ⟨f,hf,Prod.ext (by simp [splitTuple,f]) ?_⟩
    change restProduct f j=pq.2
    rw [←he]
    unfold restProduct
    apply prod_congr rfl
    intro i hi
    exact Function.update_of_ne (ne_of_mem_erase hi) _ _

/-- In the natural n+1 case the cofactor set is exactly the original
cofactorChoices of the shortened label vector whenever the designated
prime bin is nonempty. Its (1949) geometry is thus already proved. -/
def removeWord {w D : ℝ} {n : ℕ} (u : Word w D (n+1)) (j : Fin (n+1)) : Word w D n :=
  fun i=>u (j.succAbove i)

theorem remove_strictAnti {w D : ℝ} {n : ℕ} (u : Word w D (n+1)) (hu : StrictAnti u) (j : Fin (n+1)) :
    StrictAnti (removeWord u j) := by
  intro i k hik
  exact hu ((Fin.succAboveOrderEmb j).strictMono hik)

theorem rest_succAbove {n : ℕ} (f : Fin (n+1) → ℕ) (j : Fin (n+1)) :
    restProduct f j=∏i:Fin n,f (j.succAbove i) := by
  unfold restProduct
  have he : (univ : Finset (Fin n)).map (Fin.succAboveEmb j)=(univ : Finset (Fin (n+1))).erase j := by
    ext k
    simp [Fin.succAboveEmb]
  rw [←he,Finset.prod_map,Fin.coe_succAboveEmb]

theorem cofactor_remove_exact {w D : ℝ} {n : ℕ} (u : Word w D (n+1)) (j : Fin (n+1))
    (hP : (designatedBin u j).Nonempty) : cofactorAt u j=cofactorChoices (removeWord u j) := by
  ext q
  constructor
  · intro hq
    obtain ⟨f,hf,he⟩ := mem_image.mp hq
    refine mem_image.mpr ⟨fun i=>f (j.succAbove i),Fintype.mem_piFinset.mpr (fun i=>Fintype.mem_piFinset.mp hf (j.succAbove i)),?_⟩
    exact (rest_succAbove f j).symm.trans he
  · intro hq
    obtain ⟨g,hg,he⟩:=mem_image.mp hq
    obtain ⟨p,hp⟩:=hP
    let f : Fin (n+1) → ℕ := Fin.insertNth j p g
    have hf : f∈cofactorTuples u := by
      apply Fintype.mem_piFinset.mpr
      intro i
      by_cases hi:i=j
      · subst i
        simpa [f,designatedBin] using hp
      · obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hi
        simpa only [f,Fin.insertNth_apply_succAbove,removeWord,Eq1916OriginalLabels.repr] using Fintype.mem_piFinset.mp hg k
    refine mem_image.mpr ⟨f,hf,?_⟩
    rw [rest_succAbove]
    exact (prod_congr rfl (fun i _=>by simp [f])).trans he

/-- All actual cofactor primes are exactly the other distinct prime
coordinates, so squarefree and coprime to the designated p are genuine. -/
theorem pair_actual_primes {w D : ℝ} (hw:1<w) (hg:w^(-20:ℝ)≤w-D*Real.log w)
    {n : ℕ} (u : Word w D n) (hu : StrictAnti u) (j : Fin n) (pq : ℕ×ℕ)
    (hpq : pq∈boxPairs u j) : pq.1.Prime ∧ Squarefree pq.2 ∧ pq.2.Coprime pq.1 ∧
      ∀t∈pq.2.primeFactors,∃i:Fin n,i≠j ∧ t∈designatedBin u i := by
  rw [←split_image_exact] at hpq
  obtain ⟨f,hf,rfl⟩:=mem_image.mp hpq
  have hf' := tuple_prime_strictAnti hw (repr u) (fun i=>upper w D (u i)) (fun i k hik=>separated hw hg (hu hik)) hf
  let U:=((univ : Finset (Fin n)).erase j).image f
  have hprod : primeProduct U=restProduct f j := by
    unfold primeProduct U restProduct
    exact prod_image hf'.2.injective.injOn
  have hpr : ∀p∈U,p.Prime := fun p hp=>by obtain ⟨i,_,rfl⟩:=mem_image.mp hp;exact hf'.1 i
  have hnot : f j∉U := by
    intro h
    obtain ⟨i,hi,he⟩:=mem_image.mp h
    exact (ne_of_mem_erase hi) (hf'.2.injective he)
  have hs : Squarefree (primeProduct U) := OAI.Erdos970.NumberTheoryLean.IntervalBoundingSieve.squarefree_primeSet_product U hpr
  have hfac : (primeProduct U).primeFactors=U := Nat.primeFactors_prod hpr
  change (f j).Prime ∧ Squarefree (restProduct f j) ∧ (restProduct f j).Coprime (f j) ∧ _
  rw [←hprod]
  refine ⟨hf'.1 j,hs,?_,?_⟩
  · exact ((hf'.1 j).coprime_iff_not_dvd.mpr (fun h=>hnot (prime_dvd_selected (hf'.1 j) U hpr h))).symm
  · intro t ht
    change t ∈ (restProduct f j).primeFactors at ht
    rw [←hprod,hfac] at ht
    obtain ⟨i,hi,rfl⟩:=mem_image.mp ht
    exact ⟨i,ne_of_mem_erase hi,Fintype.mem_piFinset.mp hf i⟩

/-- Full pair weight never exceeds full tuple reciprocal weight. This is
exact product splitting followed by image-nonnegative transport; no
independent probability law for actual stopped visits is assumed. -/
theorem pair_mass_le_tuple {w D : ℝ} {n : ℕ} (u : Word w D n) (j : Fin n) :
    ∑pq∈boxPairs u j,pairWeight pq≤∑f∈cofactorTuples u,tupleWeight f := by
  rw [←split_image_exact]
  calc
    _≤∑f∈cofactorTuples u,pairWeight (splitTuple j f) := by
      apply sum_image_le_of_nonneg
      intro _ _
      unfold pairWeight
      positivity
    _ = _ := sum_congr rfl (fun f _=>by unfold pairWeight tupleWeight;rw [←split_product])

/-- Two strictly decreasing numeric functions with equal images are equal;
this proves full selected tuple/product equality even across different
legal label words. -/
theorem strictAnti_image_inj {n : ℕ} {f g : Fin n → ℕ} (hf : StrictAnti f) (hg : StrictAnti g)
    (hset : (Finset.univ.image f : Finset ℕ) = Finset.univ.image g) : f=g := by
  have hh (k : ℕ) : ∀i:Fin n,i.val=k → f i=g i := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hi
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt|hgt
      · have hgi : g i ∈ Finset.univ.image f := by rw [hset]; exact mem_image_of_mem g (mem_univ i)
        obtain ⟨j,_,he⟩:=mem_image.mp hgi
        have hji : j < i := by
          by_contra! hle
          exact (not_le_of_gt hlt) (he ▸ hf.antitone hle)
        have hj := ih j.val (by simpa only [←hi] using (show j.val < i.val from hji)) j rfl
        exact hji.ne (hg.injective (hj.symm.trans he))
      · have hfi : f i ∈ Finset.univ.image g := by rw [←hset]; exact mem_image_of_mem f (mem_univ i)
        obtain ⟨j,_,he⟩:=mem_image.mp hfi
        have hji : j < i := by
          by_contra! hle
          exact (not_le_of_gt hgt) (he ▸ hg.antitone hle)
        have hj := ih j.val (by simpa only [←hi] using (show j.val < i.val from hji)) j rfl
        exact hji.ne (hf.injective (hj.trans he))
  exact funext fun i=>hh i.val i rfl

/-- The full terminal-denominator sum equals the sum of the true weighted
independent box tuples over all selected labels. This recovers equality
from squarefree product injectivity and the genuine disjoint grid. -/
theorem terminal_tuple_mass_eq {w D R Γ K : ℝ} (hw:1<w) (hg:w^(-20:ℝ)≤w-D*Real.log w)
    (e:Bool) (n:ℕ) :
    (∑u∈terminalLabels w D R Γ K e n,∑f∈cofactorTuples u,tupleWeight f)=
      ∑d∈terminalProducts w D R Γ K e n,1/(d:ℝ) := by
  let L:=terminalLabels w D R Γ K e n
  let F:=primeTuples w D R Γ K 1 0 e n
  have hF : F=L.biUnion cofactorTuples := rfl
  have hdis : ∀u∈L,∀v∈L,u≠v → Disjoint (cofactorTuples u) (cofactorTuples v) := by
    intro u hu v hv hne
    obtain ⟨j,hsep⟩:=labels_separated hw hg hne
    apply Finset.disjoint_left.mpr
    intro f hfu hfv
    exact Finset.disjoint_left.mp (actualBin_disjoint hsep) (Fintype.mem_piFinset.mp hfu j) (Fintype.mem_piFinset.mp hfv j)
  have hinj : Set.InjOn (fun f : Fin n → ℕ=>∏i,f i) (F:Set (Fin n → ℕ)) := by
    intro f hf g hgm he
    have hf' := tuple_valid hw hg hf
    have hg' := tuple_valid hw hg hgm
    have hsetprod (a : Fin n → ℕ) (ha : StrictAnti a) : primeProduct (univ.image a)=∏i,a i := by
      unfold primeProduct
      exact prod_image ha.injective.injOn
    have hset := prime_product_inj (fun p hp=>by obtain ⟨i,_,rfl⟩:=mem_image.mp hp;exact hf'.1 i)
      (fun p hp=>by obtain ⟨i,_,rfl⟩:=mem_image.mp hp;exact hg'.1 i)
      ((hsetprod f hf'.2).trans (he.trans (hsetprod g hg'.2).symm))
    exact strictAnti_image_inj hf'.2 hg'.2 hset
  change _ = ∑d∈F.image (fun f=>(∏i,f i:ℕ)),1/(d:ℝ)
  rw [sum_image hinj]
  change _=∑f∈F,tupleWeight f
  rw [hF,Finset.sum_biUnion hdis]

/-- Exact overcount inequality for any finite family of sets; nonnegative
weights permit repeated labels without silently counting them twice on the
left. -/
theorem sum_biUnion_nonneg {A B : Type*} [DecidableEq A] [DecidableEq B] (L : Finset A)
    (T : A → Finset B) (f : B → ℝ) (hf : ∀b,0≤f b) :
    ∑b∈L.biUnion T,f b≤∑a∈L,∑b∈T a,f b := by
  induction L using Finset.induction_on with
  | empty=>simp
  | @insert a L ha ih =>
    rw [Finset.biUnion_insert,sum_insert ha]
    have hh := Finset.sum_union_inter (s₁:=T a) (s₂:=L.biUnion T) (f:=f)
    have hn : 0≤∑b∈T a∩L.biUnion T,f b := sum_nonneg (fun b _=>hf b)
    linarith only [hh,hn,ih]

def badProducts (w D R Γ K : ℝ) (e:Bool) (n : ℕ)
    (B : Word w D n → Fin n → Finset (ℕ×ℕ)) : Finset ℕ :=
  (terminalLabels w D R Γ K e n).biUnion (fun u=>(univ : Finset (Fin n)).biUnion
    (fun j=>(B u j).image (fun pq=>(pq.1*pq.2:ℕ))))

/-- Transport a uniform per-actual-box bad pair harmonic proportion ε
into the true terminal product mass; the explicit n factor pays for all
possible designated coordinates and avoids reliance on a unique choice. -/
theorem bad_products_mass_le {w D R Γ K : ℝ} (hw:1<w) (hg:w^(-20:ℝ)≤w-D*Real.log w)
    (e:Bool) (n:ℕ) (B : Word w D n → Fin n → Finset (ℕ×ℕ)) (ε : ℝ) (hε : 0≤ε)
    (hbad : ∀u∈terminalLabels w D R Γ K e n,∀j,
      ∑pq∈B u j,pairWeight pq≤ε*(∑pq∈boxPairs u j,pairWeight pq)) :
    ∑d∈badProducts w D R Γ K e n B,1/(d:ℝ)≤
      ε*(n:ℝ)*(∑d∈terminalProducts w D R Γ K e n,1/(d:ℝ)) := by
  let L:=terminalLabels w D R Γ K e n
  have hsum (u : Word w D n) (hu : u∈L) :
      ∑d∈(univ : Finset (Fin n)).biUnion (fun j=>(B u j).image (fun pq=>(pq.1*pq.2:ℕ))),1/(d:ℝ)≤
        ε*(n:ℝ)*(∑f∈cofactorTuples u,tupleWeight f) := by
    calc
      _≤∑j:Fin n,∑d∈(B u j).image (fun pq=>(pq.1*pq.2:ℕ)),1/(d:ℝ) := sum_biUnion_nonneg _ _ _ (fun _=>by positivity)
      _≤∑j:Fin n,∑pq∈B u j,pairWeight pq := by
        apply sum_le_sum
        intro j _
        unfold pairWeight
        exact sum_image_le_of_nonneg (f := fun d:ℕ=>1/(d:ℝ)) (fun _ _=>by positivity)
      _≤∑j:Fin n,ε*(∑f∈cofactorTuples u,tupleWeight f) := sum_le_sum (fun j _=>(hbad u hu j).trans (mul_le_mul_of_nonneg_left (pair_mass_le_tuple u j) hε))
      _=_ := by simp;ring
  calc
    _≤∑u∈L,∑d∈(univ : Finset (Fin n)).biUnion (fun j=>(B u j).image (fun pq=>(pq.1*pq.2:ℕ))),1/(d:ℝ) := sum_biUnion_nonneg L _ _ (fun _=>by positivity)
    _≤∑u∈L,ε*(n:ℝ)*(∑f∈cofactorTuples u,tupleWeight f) := sum_le_sum hsum
    _=ε*(n:ℝ)*(∑u∈L,∑f∈cofactorTuples u,tupleWeight f) := by rw [←mul_sum]
    _=_ := by rw [terminal_tuple_mass_eq hw hg]

end
end DotJac20261227.Eq1946ActualSchemeBoxTransport