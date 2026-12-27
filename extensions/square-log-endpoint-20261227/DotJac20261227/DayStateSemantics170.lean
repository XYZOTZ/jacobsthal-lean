import DotJac20261227.DayPathFamilies170
import DotJac20261227.DayScheduledOuter170
import DotJac20261227.MorningStopSemantic177
import DotJac20261227.MorningStopBeta177
import DotJac20261227.MorningStopTracking1891
import DotJac20261227.DayRootAssembly170
import DotJac20261227.DayGenuineRoot170

open Finset Real JacobsthalQueue.Cell JacobsthalQueue.FinalBridge226
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean BuchstabBridge LinearSieveFunctions
open scoped BigOperators
namespace DotJac20261227.DayStateSemantics170
open DotJac20261227.DayPathFamilies170 DotJac20261227.DayFirstStop170
open DotJac20261227.DayOuterModel170 DotJac20261227.DayOuter1893
open DotJac20261227.DayScheduledOuter170 DotJac20261227.DayActualMesh170
open DotJac20261227.DayCutoffs170 DotJac20261227.DayRootAssembly170
noncomputable section
open Classical

theorem visit_invariant (stop : Stop) (rows : Rows) (terminal : Bool)
    (I : State→Prop)
    (hstep : ∀ s Q e p,I (s,Q,e) → p∈ nextRows rows s Q e →
      I (insert p s,Q.filter (·< p),!e))
    (n : ℕ) (s Q : Finset ℕ) (e : Bool) (hi : I (s,Q,e))
    {a : State} (ha : a∈ visit stop rows terminal n s Q e) : I a := by
  induction n generalizing s Q e a with
  | zero =>
    simp only [visit,rootSet] at ha
    split at ha
    · simp only [mem_singleton] at ha; simpa [ha] using hi
    · simp at ha
  | succ n ih =>
    simp only [visit] at ha
    split at ha
    · simp only [rootSet] at ha
      split at ha
      · simp only [mem_singleton] at ha; simpa [ha] using hi
      · simp at ha
    · rcases mem_union.mp ha with ha|ha
      · simp only [rootSet] at ha
        split at ha
        · simp only [mem_singleton] at ha; simpa [ha] using hi
        · simp at ha
      · obtain ⟨p,hp,ha⟩ := mem_biUnion.mp ha
        exact ih (insert p s) (Q.filter (·< p)) (!e) (hstep s Q e p hi hp) ha

def belowSelection (all s : Finset ℕ) := all.filter (fun p=>∀ q∈ s,p< q)

theorem below_insert (all s : Finset ℕ) (p : ℕ) :
    belowSelection all (insert p s)=(belowSelection all s).filter (·< p) := by
  ext q
  simp only [belowSelection,mem_filter,mem_insert]
  constructor
  · rintro ⟨hq,h⟩
    exact ⟨⟨hq,fun j hj=> h j (Or.inr hj)⟩,h p (Or.inl rfl)⟩
  · rintro ⟨⟨hq,h⟩,hp⟩
    refine ⟨hq,?_⟩
    intro j hj
    rcases hj with rfl|hj
    · exact hp
    · exact h j hj

theorem visited_state (stop : Stop) (rows : Rows) (hrows : ∀ s Q, rows s Q⊆ Q)
    (terminal : Bool) (n : ℕ) (all : Finset ℕ)
    {a : State} (ha : a∈ visit stop rows terminal n ∅ all true) :
    a.1⊆ all ∧ a.2.1=belowSelection all a.1 ∧ a.2.2=decide (a.1.card%2=0) := by
  apply visit_invariant stop rows terminal
    (fun a => a.1⊆ all ∧ a.2.1=belowSelection all a.1 ∧ a.2.2=decide (a.1.card%2=0)) ?_
    n ∅ all true ?_ ha
  · intro s Q e p h hp
    obtain ⟨hs,hQ,he⟩ := h
    change s⊆ all at hs
    change Q=belowSelection all s at hQ
    change e=decide (s.card%2=0) at he
    have hpQ := next_sub rows hrows s Q e hp
    rw [hQ] at hpQ
    have hpa := (mem_filter.mp hpQ).1
    have hps : p∉ s := fun hh=> lt_irrefl p ((mem_filter.mp hpQ).2 p hh)
    refine ⟨insert_subset_iff.mpr ⟨hpa,hs⟩,?_,?_⟩
    · change Q.filter (·< p)=belowSelection all (insert p s)
      rw [hQ,below_insert]
    · change (!e)=decide ((insert p s).card%2=0)
      rw [he,card_insert_of_notMem hps]
      by_cases hmod : s.card%2=0
      · have ho : (s.card+1)%2≠0 := by omega
        simp [hmod,ho]
      · have ho : (s.card+1)%2=0 := by omega
        simp [hmod,ho]
  · simp [belowSelection]

/-- Every terminal visited state is actually stopped by the precise Bool
predicate; merely having even type is insufficient. -/
theorem terminal_halted (stop : Stop) (rows : Rows) (n : ℕ) (s Q : Finset ℕ) (e : Bool)
    {a : State} (ha : a∈ visit stop rows true n s Q e) :
    a.2.2=true ∧ stop a.1 a.2.1=true := by
  induction n generalizing s Q e a with
  | zero =>
    simp only [visit,rootSet] at ha
    split at ha
    · rename_i h
      simp only [mem_singleton] at ha; subst a
      have ht : halted stop s Q e=true := h.symm
      simpa [halted] using ht
    · simp at ha
  | succ n ih =>
    by_cases ht : halted stop s Q e=true
    · simp only [visit,ht,ite_true,rootSet,mem_singleton] at ha
      subst a
      simpa [halted] using ht
    · simp only [visit,ht,ite_false,rootSet,Bool.true_eq_false,empty_union] at ha
      obtain ⟨p,hp,ha⟩ := mem_biUnion.mp ha
      exact ih _ _ _ ha

theorem stopped_nonempty (stop : Stop) (rows : Rows) (n : ℕ) (all : Finset ℕ)
    (hstop : ∀ Q,stop ∅ Q=false) {a : State} (ha : a∈ visit stop rows true n ∅ all true) :
    a.1.Nonempty := by
  by_contra! h
  have hst := (terminal_halted stop rows n ∅ all true ha).2
  rw [h,hstop] at hst
  contradiction

theorem below_min {all s : Finset ℕ} {P : ℕ} (hP : P∈ s) (hmin : ∀ p∈ s,P≤ p) :
    belowSelection all s=prBelow all P := by
  ext q
  simp only [belowSelection,prBelow,mem_filter]
  exact ⟨fun h=>⟨h.1,h.2 P hP⟩,fun h=>⟨h.1,fun p hp=> h.2.trans_le (hmin p hp)⟩⟩

/-- Identify the integer node of the outer recurrence with the exact
§177.3 residue population on which the independent group lower bound is
proved. Strict endpoint at P, no artificial congruence population. -/
theorem node_eq_stop_population (Y u z P : ℕ) (s : Finset ℕ) (a : ℕ→ℤ)
    (hP : P∈ outer u z) :
    node Y s u.primesLE (prBelow (outer u z) P) a =
      (DotJac20261227.MorningStopSemantic177.nodePopulation Y P s a).card := by
  unfold node JacobsthalQueue.ExactOuterTree.actualNode JacobsthalQueue.ExactOuterTree.actualBase
  unfold DotJac20261227.MorningStopSemantic177.nodePopulation
  congr 2
  ext n
  simp only [mem_filter,JacobsthalQueue.ExactOuterTree.noHit]
  have hcast (t : ℕ) : ((t:ℤ)∣n-a t) ↔ (n:ZMod t)=(a t:ZMod t) := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero
  have hcut (t : ℕ) : t∈ u.primesLE ∨ t∈ prBelow (outer u z) P ↔ t.Prime ∧ t< P := by
    rw [←mem_union,strict_cut hP,Nat.mem_primesLE]
    have hPpos : 0< P := (Nat.mem_primesLE.mp (mem_filter.mp hP).1).2.pos
    exact ⟨fun h=>⟨h.2,by omega⟩,fun h=>⟨by omega,h.1⟩⟩
  constructor
  · rintro ⟨⟨hn,hs,hl⟩,hQ⟩
    refine ⟨hn,fun t ht=>(hcast t).mp (hs t ht),?_⟩
    intro t hp hlt hzmod
    rcases (hcut t).mpr ⟨hp,hlt⟩ with hl'|hq
    · exact hl t hl' ((hcast t).mpr hzmod)
    · exact hQ t hq ((hcast t).mpr hzmod)
  · rintro ⟨hn,hs,hl⟩
    refine ⟨⟨hn,fun t ht=>(hcast t).mpr (hs t ht),?_⟩,?_⟩
    · intro t ht ht'
      obtain ⟨hp,hlt⟩ := (hcut t).mp (Or.inl ht)
      exact hl t hp hlt ((hcast t).mp ht')
    · intro t ht ht'
      obtain ⟨hp,hlt⟩ := (hcut t).mp (Or.inr ht)
      exact hl t hp hlt ((hcast t).mp ht')

theorem parameter_exact (Y : ℕ) (z lam : ℝ) (s Q : Finset ℕ) (l : ℕ→ℝ) (e : Bool) :
    param (DotJac20261227.DayGenuineRoot170.initial Y lam z) (1/(log z)^10) l s Q e =
      DotJac20261227.MorningStopTracking1891.parameter s l (log z) Y (lam*log (log z)) := rfl

/-- Reference term at the actual stopped even node, with the strict product
of the last selected prime. It matches the literal term in
MorningStopCertifiedGroup177.actual_record_group. -/
theorem reference_eq_stop_population_term (Y u zₙ P : ℕ) (z w₀ : ℝ)
    (s : Finset ℕ) (R : StateRef) (hP : P∈ outer u zₙ)
    (hv : log (log z)≠0)
    (hband : R s (prBelow (outer u zₙ) P) true /
      DotJac20261227.MorningStopBeta177.betaMinus (log (log z)) P≤4) :
    let Q := prBelow (outer u zₙ) P
    let v := log (log z)
    let ratio := R s Q true / DotJac20261227.MorningStopBeta177.betaMinus v P
    ref ((Y:ℝ)*V w₀) E v (endpointBeta z w₀) u.primesLE R s Q true =
      ((Y:ℝ)/(∏ p∈ s,(p:ℝ)) * DotJac20261227.OddPrimeProduct177.primeBase P)*
        (2*E*log (ratio-1)/ratio) := by
  let Q := prBelow (outer u zₙ) P
  let v := log (log z)
  let b := DotJac20261227.MorningStopBeta177.betaMinus v P
  let ratio := R s Q true/b
  have hb : beta E v (u.primesLE∪Q)=b := by
    dsimp only [Q,b,v]
    rw [strict_cut hP,beta_true,strict_V_is_primeBase]
    rfl
  change mass ((Y:ℝ)*V w₀) s*C (endpointBeta z w₀) extendedEven (R s Q true)
    (beta E v (u.primesLE∪Q)) = _
  rw [hb]
  unfold C
  change mass ((Y:ℝ)*V w₀) s*(endpointBeta z w₀*(extendedEven ratio / b))=_
  rw [even_formula hband]
  have hE := E_pos.ne'
  have hV := (true_product_pos w₀).ne'
  have hP' := (DotJac20261227.OddPrimeProduct177.primeBase_pos P).ne'
  have hκb : endpointBeta z w₀/b=DotJac20261227.OddPrimeProduct177.primeBase P / V w₀ := by
    unfold endpointBeta
    dsimp only [b,v,DotJac20261227.MorningStopBeta177.betaMinus]
    change (1/(E*log (log z)*V w₀))/(1/(E*log (log z)*DotJac20261227.OddPrimeProduct177.primeBase P))=_
    field_simp [hE,hV,hP',hv]
  change mass ((Y:ℝ)*V w₀) s*(endpointBeta z w₀*((2*E*log (ratio-1)/ratio)/b)) =
    ((Y:ℝ)/(∏ p∈s,(p:ℝ))*DotJac20261227.OddPrimeProduct177.primeBase P)*(2*E*log (ratio-1)/ratio)
  calc
    _=((Y:ℝ)/(∏ p∈s,(p:ℝ))*(V w₀*(endpointBeta z w₀/b)))*(2*E*log (ratio-1)/ratio) := by
      unfold mass
      ring
    _=_ := by
      have hCancel : V w₀*(DotJac20261227.OddPrimeProduct177.primeBase P/V w₀)=DotJac20261227.OddPrimeProduct177.primeBase P := by field_simp [hV]
      rw [hκb,hCancel]
end
end DotJac20261227.DayStateSemantics170
