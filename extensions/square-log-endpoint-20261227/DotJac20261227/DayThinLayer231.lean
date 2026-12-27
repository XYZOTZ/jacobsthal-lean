import DotJac20261227.DayThinActualFamily231
import DotJac20261227.DayThinTerminal231
import DotJac20261227.DayLayerRecurrence231

open Finset Real Filter JacobsthalQueue.Cell JacobsthalQueue.FinalBridge226
open scoped BigOperators Topology
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open BuchstabBridge LinearSieveFunctions NormalizedDeficits
namespace DotJac20261227.DayThinLayer231
open DotJac20261227.DayThinActualFamily231 DotJac20261227.DayThinObservables231
open DotJac20261227.DayThinOneColumn231 DotJac20261227.DayThinTerminal231
open DotJac20261227.DayThinTestingState231 DotJac20261227.DayTestingRecurrenceCore231
open DotJac20261227.DayThinRates230 DotJac20261227.DayThinRetention230
open DotJac20261227.DayThinActualRetention230 DotJac20261227.DayThinBetaWalkFields230
open DotJac20261227.DayThinTestingLeaves230 DotJac20261227.Eq1916WordRows
open DotJac20261227.DayThinCanonicalWalk230 DotJac20261227.Eq1946ActualSchemeTests
open DotJac20261227.DayOuterModel170 DotJac20261227.DayOuter1893 DotJac20261227.DayActualMesh170
open DotJac20261227.DayBernoulli231 DotJac20261227.DayLayerRecurrence231
open DotJac20261227.MorningBetaMesh170
noncomputable section
open Classical

/-- Exact layer (1935), evaluated on its real retained list and integer
residue map, with the common interval shifted back to the legacy 1..J
outer-node count implementation. -/
def zList (J:ℕ) (w δ R M:ℝ) (e₀:Bool) (a:ℕ→ℤ) (I:List ℕ) : ℝ :=
  discrepancy J (cutoffLow w) (shifted a) M E (log w) (beta E (log w) (cutoffLow w))
    (stateRef w R) I.toFinset (available w δ I) (bitAt e₀ I.length)

def Zlayer (J:ℕ) (w δ R lam M:ℝ) (e₀:Bool) (a:ℕ→ℤ) (L:LayerSample w) (n:ℕ):ℝ :=
  ∑I∈GAt w δ R lam e₀ L n,ΔWeight w I*zList J w δ R M e₀ a I

lemma walk_length {w δ R lam r b C:ℝ} {e₀ e:Bool} {I:List ℕ}
    (path:ActualWalk w δ R lam e₀ I r b C e):I.length  ≤  height w := by
  induction path with
  | root=>simp
  | @step I r b C e p path hn ht hp hord hkeep ih=>simp;omega

lemma walk_unique_fields {w δ R lam r b C r' b' C':ℝ} {e₀ e e':Bool} {I:List ℕ}
    (path:ActualWalk w δ R lam e₀ I r b C e)
    (path':ActualWalk w δ R lam e₀ I r' b' C' e') : r=r' ∧ C=C' ∧ e=e' := by
  have h:=walk_index_fields path
  have h':=walk_index_fields path'
  exact ⟨h.2.2.2.1.trans h'.2.2.2.1.symm,h.2.2.2.2.1.trans h'.2.2.2.2.1.symm,h.2.2.2.2.2.trans h'.2.2.2.2.2.symm⟩

/-- On each actual nonterminal layer column, the source row is exactly
the true Euler-coordinate keep set, not just a superset. -/
lemma row_eq_keep {w δ R lam:ℝ} {e₀:Bool} {L:LayerSample w} {n:ℕ} {I:List ℕ}
    (hI:I∈GAt w δ R lam e₀ L n\LAt w δ R lam e₀ L n)
    {r b C:ℝ} {e:Bool} (path:ActualWalk w δ R lam e₀ I r b C e):
    row w δ R lam e₀ I=keepTest w (available w δ I) r e := by
  obtain ⟨hlen,_,hsel⟩:=mem_GAt.mp (mem_sdiff.mp hI).1
  have hnot:= (mem_sdiff.mp hI).2
  have htr : ¬(I.length=height w ∨ (r  ≤  10*log w ∧ C < lam*log w+2*parameterA w)):=by
    intro h
    exact hnot (mem_LAt.mpr ⟨hlen,⟨r,b,C,e,actual_walk_iff.mp path,fun _=>h⟩,hsel⟩)
  have hlenlt: I.length < height w := lt_of_le_of_ne (walk_length path) (fun he=>htr (Or.inl he))
  have hearly:¬(r  ≤  10*log w ∧ C < lam*log w+2*parameterA w):=fun h=>htr (Or.inr h)
  ext p
  simp only [row,keepTest,available,mem_filter]
  constructor
  · rintro ⟨hp,r',b',C',e',hp',_,_,_,hord,hkeep⟩
    have ⟨he,_,hee⟩:=walk_unique_fields path (actual_walk_iff.mpr hp')
    rw [←he,←hee] at hkeep
    exact ⟨⟨hp,hord⟩,hkeep⟩
  · rintro ⟨⟨hp,hord⟩,hk⟩
    exact ⟨hp,⟨r,b,C,e,actual_walk_iff.mp path,hlenlt,hearly,hp,hord,hk⟩⟩

lemma row_terminal_empty {w δ R lam:ℝ} {e₀:Bool} {L:LayerSample w} {n:ℕ} {I:List ℕ}
    (hI:I∈LAt w δ R lam e₀ L n):row w δ R lam e₀ I=∅ := by
  obtain ⟨hlen,⟨r,b,C,e,hpath,htr⟩,_⟩:=mem_LAt.mp hI
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨r',b',C',e',hp',hlt,hnot,_,_,_⟩:=(mem_filter.mp hp).2
  have ⟨he,hC,_⟩:=walk_unique_fields (actual_walk_iff.mpr hpath) (actual_walk_iff.mpr hp')
  rcases htr rfl with hh|hh
  · omega
  · exact hnot (by rw [←he,←hC];exact hh)

lemma append_weight {w:ℝ} {I:List ℕ} {p:ℕ} (hp:p∉I) :
    ΔWeight w (I++[p])=ΔWeight w I*Δ w p := by
  have hset:(I++[p]).toFinset=insert p I.toFinset:=by ext q;simp
  unfold ΔWeight
  rw [hset,prod_insert (by simpa only [List.mem_toFinset] using hp)]
  ring

lemma append_zList (J:ℕ) (w δ R M:ℝ) (e₀:Bool) (a:ℕ→ℤ) (I:List ℕ) (p:ℕ):
    zList J w δ R M e₀ a (I++[p])=
      discrepancy J (cutoffLow w) (shifted a) M E (log w) (beta E (log w) (cutoffLow w))
        (stateRef w R) (insert p I.toFinset) (prBelow (available w δ I) p) (!bitAt e₀ I.length) := by
  have hset:(I++[p]).toFinset=insert p I.toFinset:=by ext q;simp
  unfold zList
  rw [hset,available_append]
  simp only [List.length_append,List.length_cons,List.length_nil,zero_add,bitAt]

/-- Real conditional layer inequality (1936) on the actual prefix
family. The only premises are its two passed literal W tests and the
true source root geometry; each local comparison is derived. -/
theorem layer_1936 {δ:ℝ} (hδ:0 < δ) (hδ' : δ < 1) :
    ∀ᶠ w:ℝ in atTop,∀ (J:ℕ) (R lam M:ℝ) (e₀:Bool) (a:ℕ→ℤ) (L:LayerSample w) (n:ℕ),
      0 ≤ M → (if e₀ then 2*cutoffBeta w δ  ≤  R else cutoffBeta w δ  ≤  R) →
      |Wobs J w a (GAt w δ R lam e₀ L n)-M*sPrime w (GAt w δ R lam e₀ L n)|  ≤  M/w^6 →
      |Wobs J w a (LAt w δ R lam e₀ L n)-M*sPrime w (LAt w δ R lam e₀ L n)|  ≤  M/w^6 →
      (∑S∈(testP w δ).powerset,weight (testP w δ) (fun p=>(Δ w p)⁻¹) S*
        (∑I∈GAt w δ R lam e₀ L n\LAt w δ R lam e₀ L n,
           ∑p∈(row w δ R lam e₀ I).filter (fun p=>p∈S),ΔWeight w I*Δ w p*zList J w δ R M e₀ a (I++[p])))
        -3*(M/w^6)-(sieveA+1)*M*sPrime w (LAt w δ R lam e₀ L n)
         ≤  Zlayer J w δ R lam M e₀ a L n := by
  filter_upwards [actual_one_column hδ hδ',actual_terminal hδ hδ',
    actual_sampling_rates hδ hδ',eventually_gt_atTop (1:ℝ)] with w hone ht hrate hw
  intro J R lam M e₀ a L n hM hroot hW hWL
  let G:=GAt w δ R lam e₀ L n
  let T:=LAt w δ R lam e₀ L n
  let d:=ΔWeight w
  let b:=fun I:List ℕ=>base J I.toFinset (cutoffLow w) (shifted a)
  let m:=fun I:List ℕ=>mass M I.toFinset
  let z:=zList J w δ R M e₀ a
  have hTG:T⊆G:=LAt_subset_GAt w δ R lam e₀ L n
  have hΔ:∀p∈testP w δ,0 < Δ w p:=fun p hp=>zero_lt_one.trans (hrate p hp).2.2.2.2.2.1
  have hd:∀I∈G,0 ≤ d I:=by
    intro I hI
    obtain ⟨_,⟨r,b,C,e,hp⟩,_⟩:=mem_GAt.mp hI
    exact prod_nonneg fun p hp'=> (hΔ p (walk_mem_test hp p (List.mem_toFinset.mp hp'))).le
  have hwalk:∀I∈G,∃r b C e,ActualWalk w δ R lam e₀ I r b C e:=by
    intro I hI
    obtain ⟨_,⟨r,b,C,e,hp⟩,_⟩:=mem_GAt.mp hI
    exact ⟨r,b,C,e,actual_walk_iff.mpr hp⟩
  have hwalkT:∀I∈T,∃r b C e,ActualWalk w δ R lam e₀ I r b C e:=fun I hI=>hwalk I (hTG hI)
  have hW' : |∑I∈G,d I*(b I-m I)|  ≤  M/w^6:=by
    rw [Wobs_error J w δ R lam M e₀ a G hwalk]
    exact hW
  have hWT' : |∑I∈T,d I*(b I-m I)|  ≤  M/w^6:=by
    rw [Wobs_error J w δ R lam M e₀ a T hwalkT]
    exact hWL
  have hs:∀I∈G\T,sign (bitAt e₀ n) (b I-m I)+∑p∈row w δ R lam e₀ I,z (I++[p])  ≤  z I:=by
    intro I hI
    obtain ⟨r,b',C,e,hp⟩:=hwalk I (mem_sdiff.mp hI).1
    have he: e=bitAt e₀ I.length:=(walk_index_fields hp).2.2.2.2.2
    have hn:I.length=n:=(mem_GAt.mp (mem_sdiff.mp hI).1).1
    have hh:=hone J (shifted a) M R lam e₀ I r b' C e hM hp hroot
    dsimp only at hh
    have hr:=row_eq_keep hI hp
    change sign (bitAt e₀ n) (b I-m I)+∑p∈row w δ R lam e₀ I,zList J w δ R M e₀ a (I++[p])  ≤  zList J w δ R M e₀ a I
    rw [hr]
    simp_rw [append_zList]
    unfold zList
    rw [←he,←(he.trans (congrArg (bitAt e₀) hn))]
    change signed e (b I-m I)+_  ≤  _
    exact hh
  have hterm:∀I∈T,-(b I+sieveA*m I)  ≤  z I:=by
    intro I hI
    obtain ⟨r,b',C,e,hp⟩:=hwalkT I hI
    have hh:=ht J (shifted a) M R lam e₀ I r b' C e hM hp hroot
    dsimp only at hh
    unfold z zList
    rw [←(walk_index_fields hp).2.2.2.2.2]
    exact hh
  have hsum:(∑I∈T,d I*m I)=M*sPrime w T:=by
    unfold sPrime
    rw [mul_sum]
    apply sum_congr rfl
    intro I hI
    obtain ⟨r,b',C,e,hp⟩:=hwalkT I hI
    change d I*mass M I.toFinset=M*(d I*pathWeight I)
    rw [mass_from_pathWeight hp]
    ring
  have hh:=conditional_layer (testP w δ) G T hTG (row w δ R lam e₀) (bitAt e₀ n) d b m z
    (Δ w) (fun I p=>z (I++[p])) (M/w^6) _ (by positivity) hd hW' hWT' hs hterm
    (fun I _=>filter_subset ..) hΔ
  rw [hsum] at hh
  convert hh using 1 <;> first | rfl | ring

#print axioms row_eq_keep
#print axioms row_terminal_empty
#print axioms append_weight
#print axioms append_zList
#print axioms layer_1936
end
end DotJac20261227.DayThinLayer231
