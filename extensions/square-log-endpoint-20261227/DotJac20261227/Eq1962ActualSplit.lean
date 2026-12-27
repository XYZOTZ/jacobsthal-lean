import DotJac20261227.Eq1962ActualResidues

open Filter Finset
open scoped BigOperators
namespace DotJac20261227.Eq1962ActualSplit
noncomputable section
open DotJac20261227.Eq1962ActualResidues
open DotJac20261227.Eq1939SourceVariance
open JacobsthalQueue.ColumnJointMoments
set_option maxHeartbeats 5000000

variable {I : Type*} [Fintype I]

/-- A partition of CRT coordinates can cross the small/large sieve split;
this is essential because (1959) separates primes dividing H from those
not dividing H. -/
def joinPi (r : I→ℕ) (side : I→Prop) [DecidablePred side] :
    ((∀i : {i // side i},Fin (r i.val)) × (∀i : {i // ¬side i},Fin (r i.val))) ≃ (∀i,Fin (r i)) where
  toFun x i := if h : side i then x.1 ⟨i,h⟩ else x.2 ⟨i,h⟩
  invFun f := (fun i=>f i.val,fun i=>f i.val)
  left_inv x := by
    apply Prod.ext <;> funext i <;> simp [i.property]
  right_inv f := by
    funext i
    by_cases hi : side i <;> simp [hi]

def part0 (r : I→ℕ) (side : I→Prop) [DecidablePred side] := ∏i : {i // side i},r i.val
def part1 (r : I→ℕ) (side : I→Prop) [DecidablePred side] := ∏i : {i // ¬side i},r i.val

theorem product_partition (r : I→ℕ) (side : I→Prop) [DecidablePred side] :
    part0 r side*part1 r side = ∏i,r i := by
  classical
  unfold part0 part1
  rw [←Finset.prod_filter_mul_prod_filter_not (univ : Finset I) side r]
  congr 1 <;> rw [←Finset.prod_subtype] <;> simp

def splitCRT (r : I→ℕ) (hr : ∀i,0<r i) (hc : ∀i j,i≠j→(r i).Coprime (r j))
    (side : I→Prop) [DecidablePred side] :
    (ZMod (part0 r side) × ZMod (part1 r side)) ≃ (∀i,Fin (r i)) :=
  (Equiv.prodCongr
    (decodeEquiv (fun i : {i // side i}=>r i.val) (fun i=>hr i.val)
      (fun i j h=>hc i.val j.val (fun he=>h (Subtype.ext he))))
    (decodeEquiv (fun i : {i // ¬side i}=>r i.val) (fun i=>hr i.val)
      (fun i j h=>hc i.val j.val (fun he=>h (Subtype.ext he))))).trans (joinPi r side)

theorem splitCRT_apply (r : I→ℕ) (hr : ∀i,0<r i) (hc : ∀i j,i≠j→(r i).Coprime (r j))
    (side : I→Prop) [DecidablePred side] (a : ZMod (part0 r side) × ZMod (part1 r side)) (i : I) :
    ((splitCRT r hr hc side a i).val) = (if side i then a.1.val % r i else a.2.val % r i) := by
  let e0 := decodeEquiv (fun j : {j // side j}=>r j.val) (fun j=>hr j.val)
    (fun j k h=>hc j.val k.val (fun he=>h (Subtype.ext he)))
  let e1 := decodeEquiv (fun j : {j // ¬side j}=>r j.val) (fun j=>hr j.val)
    (fun j k h=>hc j.val k.val (fun he=>h (Subtype.ext he)))
  change @Fin.val (r i) (if h : side i then e0 a.1 ⟨i,h⟩ else e1 a.2 ⟨i,h⟩) = _
  by_cases hi : side i
  · rw [dite_eq_left hi,ite_eq_left hi]
    rfl
  · rw [dite_eq_right hi,ite_eq_right hi]
    rfl

variable {P : Type*} [Fintype P] [LinearOrder P]

abbrev Index (A : Finset ℕ) (P : Type*) := Sum {t // t∈A} P

def rMod (A : Finset ℕ) (q : P→ℕ) : Index A P→ℕ := Sum.elim Subtype.val q

omit [Fintype P] [LinearOrder P] in
theorem rMod_pos (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : P→ℕ) (hq : ∀p,0<q p) :
    ∀i,0<rMod A q i := by
  rintro (i|i)
  · exact (hA i.val i.property).pos
  · exact hq i

omit [Fintype P] [LinearOrder P] in
theorem rMod_coprime (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : P→ℕ)
    (hc : ∀p r,p≠r→(q p).Coprime (q r)) (hcross : ∀t∈A,∀p,t.Coprime (q p)) :
    ∀i j,i≠j→(rMod A q i).Coprime (rMod A q j) := by
  intro i j h
  cases i with
  | inl i=>
    cases j with
    | inl j=>exact small_coprime A hA i j (fun he=>h (congrArg Sum.inl he))
    | inr j=>exact hcross i.val i.property j
  | inr i=>
    cases j with
    | inl j=>exact (hcross j.val j.property i).symm
    | inr j=>exact hc i j (fun he=>h (congrArg Sum.inr he))

def sumPi (A : Finset ℕ) (q : P→ℕ) : (∀i,Fin (rMod A q i)) ≃
    (Eq1939SourceVariance.Small A × (∀p,Fin (q p))) where
  toFun f := (fun t=>f (Sum.inl t),fun p=>f (Sum.inr p))
  invFun x i := match i with | Sum.inl t => x.1 t | Sum.inr p => x.2 p
  left_inv f := by funext i;cases i <;> rfl
  right_inv x := by cases x;rfl

abbrev actualSide (A : Finset ℕ) (q : P→ℕ) (H : ℕ) (i : Index A P) := rMod A q i ∣ H

abbrev sourceT0 (A : Finset ℕ) (q : P→ℕ) (H : ℕ) := part0 (rMod A q) (actualSide A q H)
abbrev sourceT1 (A : Finset ℕ) (q : P→ℕ) (H : ℕ) := part1 (rMod A q) (actualSide A q H)

def sourceJoint (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : P→ℕ) (hq : ∀p,0<q p)
    (hc : ∀p r,p≠r→(q p).Coprime (q r)) (hcross : ∀t∈A,∀p,t.Coprime (q p)) (H : ℕ) :
    (ZMod (sourceT0 A q H) × ZMod (sourceT1 A q H)) ≃ (Eq1939SourceVariance.Small A × (∀p,Fin (q p))) :=
  (splitCRT (rMod A q) (rMod_pos A hA q hq) (rMod_coprime A hA q hc hcross) (actualSide A q H)).trans (sumPi A q)

omit [LinearOrder P] in
/-- Each actual test position is decoded from exactly the modulus in (1959)
that contains its prime, regardless of which sieve layer it belongs to. -/
theorem sourceJoint_left (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : P→ℕ) (hq : ∀p,0<q p)
    (hc : ∀p r,p≠r→(q p).Coprime (q r)) (hcross : ∀t∈A,∀p,t.Coprime (q p)) (H : ℕ)
    (a : ZMod (sourceT0 A q H) × ZMod (sourceT1 A q H)) (t : {t // t∈A}) :
    (((sourceJoint A hA q hq hc hcross H a).1 t).val) = (if t.val∣H then a.1.val%t.val else a.2.val%t.val) := by
  exact splitCRT_apply (rMod A q) (rMod_pos A hA q hq) (rMod_coprime A hA q hc hcross) (actualSide A q H) a (Sum.inl t)

omit [LinearOrder P] in
theorem sourceJoint_right (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : P→ℕ) (hq : ∀p,0<q p)
    (hc : ∀p r,p≠r→(q p).Coprime (q r)) (hcross : ∀t∈A,∀p,t.Coprime (q p)) (H : ℕ)
    (a : ZMod (sourceT0 A q H) × ZMod (sourceT1 A q H)) (p : P) :
    (((sourceJoint A hA q hq hc hcross H a).2 p).val) = (if q p∣H then a.1.val%q p else a.2.val%q p) := by
  exact splitCRT_apply (rMod A q) (rMod_pos A hA q hq) (rMod_coprime A hA q hc hcross) (actualSide A q H) a (Sum.inr p)

def sourceForbidden (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : P→ℕ) (hq : ∀p,0<q p)
    (hc : ∀p r,p≠r→(q p).Coprime (q r)) (hcross : ∀t∈A,∀p,t.Coprime (q p)) (H : ℕ)
    (E : Finset (Eq1939SourceVariance.Small A × (∀p,Fin (q p)))) : Finset (ZMod (sourceT0 A q H) × ZMod (sourceT1 A q H)) :=
  E.map (sourceJoint A hA q hq hc hcross H).symm.toEmbedding

omit [LinearOrder P] in
theorem sourceForbidden_mem (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : P→ℕ) (hq : ∀p,0<q p)
    (hc : ∀p r,p≠r→(q p).Coprime (q r)) (hcross : ∀t∈A,∀p,t.Coprime (q p)) (H : ℕ)
    (E : Finset (Eq1939SourceVariance.Small A × (∀p,Fin (q p))))
    (a : ZMod (sourceT0 A q H) × ZMod (sourceT1 A q H)) :
    a ∈ sourceForbidden A hA q hq hc hcross H E ↔ sourceJoint A hA q hq hc hcross H a ∈ E := by
  simp [sourceForbidden]

omit [LinearOrder P] in
theorem source_product (A : Finset ℕ) (q : P→ℕ) (H : ℕ) :
    sourceT0 A q H*sourceT1 A q H=T0 A*T1 q := by
  rw [product_partition]
  simp [rMod,T0,T1,Fintype.prod_sum_type]

theorem sourceForbidden_budget (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : P→ℕ) (hq : ∀p,0<q p)
    (hc : ∀p r,p≠r→(q p).Coprime (q r)) (hcross : ∀t∈A,∀p,t.Coprime (q p)) (H : ℕ)
    (E : Finset (Eq1939SourceVariance.Small A × (∀p,Fin (q p)))) (b : ℝ)
    (h0 : 0<sourceT0 A q H) (h1 : 0<sourceT1 A q H)
    (hE : (E.card:ℝ)≤((pop A q).card:ℝ)*b) :
    ((sourceForbidden A hA q hq hc hcross H E).card:ℝ)/((sourceT0 A q H:ℝ)*(sourceT1 A q H:ℝ))≤b := by
  have h0r : 0<(sourceT0 A q H:ℝ) := by exact_mod_cast h0
  have h1r : 0<(sourceT1 A q H:ℝ) := by exact_mod_cast h1
  apply (div_le_iff₀ (mul_pos h0r h1r)).mpr
  rw [pop_card,←source_product A q H,Nat.cast_mul] at hE
  rw [sourceForbidden,card_map]
  exact hE.trans_eq (mul_comm _ _)

end
end DotJac20261227.Eq1962ActualSplit
#print axioms DotJac20261227.Eq1962ActualSplit.splitCRT_apply
#print axioms DotJac20261227.Eq1962ActualSplit.sourceJoint_left
#print axioms DotJac20261227.Eq1962ActualSplit.sourceJoint_right
#print axioms DotJac20261227.Eq1962ActualSplit.sourceForbidden_mem
#print axioms DotJac20261227.Eq1962ActualSplit.sourceForbidden_budget