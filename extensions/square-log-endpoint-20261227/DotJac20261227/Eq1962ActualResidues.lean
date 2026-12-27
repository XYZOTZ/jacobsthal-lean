import DotJac20261227.Eq1939SourceVariance
import Mathlib.Data.Nat.ChineseRemainder
import DotJac20261227.Eq1962SparseLaw

open Finset Filter
open scoped BigOperators Function
namespace DotJac20261227.Eq1962ActualResidues
noncomputable section
open DotJac20261227.Eq1939SourceVariance
open JacobsthalQueue.ColumnJointMoments JacobsthalQueue.ColumnExpectation JacobsthalQueue.ResidueMoments
open DotJac20261227.Eq1962SparseLaw
open DotJac20261227.Eq1962SparsePrimeBin
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
set_option maxHeartbeats 5000000

variable {I : Type*} [Fintype I]

/-- Canonical reduction of a CRT lift to the actual forbidden positions. -/
def decode (q : I → ℕ) (hq : ∀i,0<q i) (a : ZMod (∏i,q i)) : ∀i,Fin (q i) :=
  fun i=>⟨a.val % q i,Nat.mod_lt _ (hq i)⟩

theorem decode_surj (q : I → ℕ) (hq : ∀i,0<q i)
    (hc : ∀i j,i≠j→(q i).Coprime (q j)) : Function.Surjective (decode q hq) := by
  classical
  have hQ : 0<∏i,q i := prod_pos (fun i _=>hq i)
  let : NeZero (∏i,q i) := ⟨hQ.ne'⟩
  intro x
  let a:=fun i=>(x i).val
  have hne : ∀i∈(univ : Finset I),q i≠0 := fun i _=>(hq i).ne'
  have hp : Set.Pairwise (↑(univ : Finset I)) (Nat.Coprime on q) := fun i _ j _ h=>hc i j h
  let n := Nat.chineseRemainderOfFinset a q univ hne hp
  have hn : (n:ℕ)<∏i,q i := Nat.chineseRemainderOfFinset_lt_prod a q hne hp
  refine ⟨((n:ℕ):ZMod (∏i,q i)),?_⟩
  funext i
  apply Fin.ext
  change (((n:ℕ):ZMod (∏i,q i)).val)%q i=(x i).val
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt hn]
  have he := n.property i (mem_univ i)
  change (n:ℕ)%q i = (x i).val%q i at he
  simpa only [Nat.mod_eq_of_lt (x i).isLt] using he

def decodeEquiv (q : I → ℕ) (hq : ∀i,0<q i)
    (hc : ∀i j,i≠j→(q i).Coprime (q j)) : ZMod (∏i,q i) ≃ (∀i,Fin (q i)) := by
  classical
  have hQ : 0<∏i,q i := prod_pos (fun i _=>hq i)
  letI : NeZero (∏i,q i) := ⟨hQ.ne'⟩
  let e : ZMod (∏i,q i) ≃ (∀i,Fin (q i)) := Fintype.equivOfCardEq (by simp [Fintype.card_pi])
  exact Equiv.ofBijective (decode q hq) ⟨(Finite.injective_iff_surjective_of_equiv e).mpr (decode_surj q hq hc),decode_surj q hq hc⟩

@[simp] theorem decodeEquiv_apply (q : I → ℕ) (hq : ∀i,0<q i)
    (hc : ∀i j,i≠j→(q i).Coprime (q j)) (a : ZMod (∏i,q i)) :
    decodeEquiv q hq hc a=decode q hq a := rfl

variable {P : Type*} [Fintype P] [LinearOrder P]

abbrev T0 (A : Finset ℕ) := ∏t : {t // t∈A},t.val
abbrev T1 (q : P→ℕ) := ∏p,q p

theorem T0_eq (A : Finset ℕ) : T0 A=∏t∈A,t := prod_attach A id

theorem small_coprime (A : Finset ℕ) (hA : ∀t∈A,t.Prime) :
    ∀t u : {t // t∈A},t≠u→t.val.Coprime u.val := by
  intro t u h
  apply (Nat.coprime_primes (hA t.val t.property) (hA u.val u.property)).mpr
  exact fun he=>h (Subtype.ext he)

def joint (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : P→ℕ) (hq : ∀p,0<q p)
    (hc : ∀p r,p≠r→(q p).Coprime (q r)) :
    (ZMod (T0 A) × ZMod (T1 q)) ≃ (Eq1939SourceVariance.Small A × (∀p,Fin (q p))) :=
  Equiv.prodCongr (decodeEquiv (fun t : {t // t∈A}=>t.val) (fun t=>(hA t.val t.property).pos) (small_coprime A hA))
     (decodeEquiv q hq hc)

/-- Push the actual finite bad event through the canonical CRT lift, with
no enlargement of the event and no fictitious uniform prime sample. -/
def forbidden (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : P→ℕ) (hq : ∀p,0<q p)
    (hc : ∀p r,p≠r→(q p).Coprime (q r))
    (E : Finset (Eq1939SourceVariance.Small A × (∀p,Fin (q p)))) : Finset (ZMod (T0 A) × ZMod (T1 q)) :=
  E.map (joint A hA q hq hc).symm.toEmbedding

omit [LinearOrder P] in
theorem forbidden_mem (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : P→ℕ) (hq : ∀p,0<q p)
    (hc : ∀p r,p≠r→(q p).Coprime (q r))
    (E : Finset (Eq1939SourceVariance.Small A × (∀p,Fin (q p)))) (a : ZMod (T0 A) × ZMod (T1 q)) :
    a∈forbidden A hA q hq hc E ↔
      (decode (fun t : {t // t∈A}=>t.val) (fun t=>(hA t.val t.property).pos) a.1,decode q hq a.2)∈ E := by
  change a∈E.map (joint A hA q hq hc).symm.toEmbedding ↔ _
  rw [Finset.mem_map]
  constructor
  · rintro ⟨b,hb,h⟩
    rw [←h]
    change joint A hA q hq hc ((joint A hA q hq hc).symm b) ∈ E
    simpa using hb
  · intro h
    refine ⟨joint A hA q hq hc a,h,?_⟩
    simp

theorem pop_card (A : Finset ℕ) (q : P→ℕ) : (pop A q).card=T0 A*T1 q := by
  unfold pop T0 T1 assignments
  simp only [card_product,card_univ,Fintype.card_pi,Fintype.card_fin,Fintype.card_piFinset]

theorem forbidden_budget (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : P→ℕ) (hq : ∀p,0<q p)
    (hc : ∀p r,p≠r→(q p).Coprime (q r))
    (E : Finset (Eq1939SourceVariance.Small A × (∀p,Fin (q p)))) (b : ℝ)
    (hE : (E.card:ℝ)≤((pop A q).card:ℝ)*b) :
    ((forbidden A hA q hq hc E).card:ℝ)/((T0 A:ℝ)*(T1 q:ℝ))≤b := by
  have h0 : 0<T0 A := prod_pos (fun t _=>(hA t.val t.property).pos)
  have h1 : 0<T1 q := prod_pos (fun p _=>hq p)
  have h0r : 0<(T0 A:ℝ) := by exact_mod_cast h0
  have h1r : 0<(T1 q:ℝ) := by exact_mod_cast h1
  apply (div_le_iff₀ (mul_pos h0r h1r)).mpr
  rw [pop_card,Nat.cast_mul] at hE
  rw [forbidden,card_map]
  exact hE.trans_eq (mul_comm _ _)

end
end DotJac20261227.Eq1962ActualResidues
#print axioms DotJac20261227.Eq1962ActualResidues.decode_surj
#print axioms DotJac20261227.Eq1962ActualResidues.decodeEquiv
#print axioms DotJac20261227.Eq1962ActualResidues.forbidden_mem
#print axioms DotJac20261227.Eq1962ActualResidues.forbidden_budget