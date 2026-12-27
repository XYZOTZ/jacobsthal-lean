import ColumnPairMoment160
import ProductIndependence160
import Mathlib.Data.Nat.ChineseRemainder
open Finset
open scoped BigOperators
namespace JacobsthalQueue.ConditionedColumn
noncomputable section
open ColumnJointMoments ColumnExpectation ColumnPairMoment
variable {P : Type*} [Fintype P] [DecidableEq P]

omit [Fintype P] in
theorem modEq_product (U : Finset P) (q : P→ℕ)
    (hc : ∀ p ∈ U,∀ r ∈ U, p≠r → (q p).Coprime (q r)) {a b : ℕ}
    (h : ∀ p ∈ U, a%q p=b%q p) : a%(∏ p∈U,q p)=b%(∏ p∈U,q p) := by
  induction U using Finset.induction_on with
  | empty => simp [Nat.mod_one]
  | @insert p U hp IH =>
    have hc' : (q p).Coprime (∏ r∈U,q r) := Nat.coprime_prod_right_iff.mpr
      (fun r hr => hc p (mem_insert_self _ _) r (mem_insert_of_mem hr) (fun e => hp (e.symm ▸ hr)))
    rw [prod_insert hp]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc').mp ⟨h p (mem_insert_self _ _),
      IH (fun r hr s hs hne => hc r (mem_insert_of_mem hr) s (mem_insert_of_mem hs) hne) (fun r hr => h r (mem_insert_of_mem hr))⟩

/-- Actual fixed residue row size ≤ floor(Y/d_U)+1, where d_U is the
product of pairwise coprime selected moduli. No uniform prime distribution
or asymptotic premise is needed. -/
theorem hit_progression_bound (S : Finset ℕ) (Y : ℕ) (hS : ∀ a∈S, a ≤ Y)
    (U : Finset P) (q : P→ℕ) (hc : ∀ p∈U,∀ r∈U,p≠r → (q p).Coprime (q r))
    (ω : ∀ p, Fin (q p)) : (hitPositions S q U ω).card ≤ Y/(∏ p∈U,q p)+1 := by
  let d := ∏ p∈U,q p
  let R := hitPositions S q U ω
  have hcard : (Icc 0 (Y/d)).card = Y/d+1 := by simp [Nat.card_Icc]
  rw [← hcard]
  apply card_le_card_of_injOn (fun a : ℕ => a/d)
  · intro a ha
    exact mem_Icc.mpr ⟨Nat.zero_le _,Nat.div_le_div_right (hS a (mem_filter.mp ha).1)⟩
  · intro a ha b hb he
    have hh : a%d=b%d := modEq_product U q hc (fun p hp => ((mem_filter.mp ha).2 p hp).trans ((mem_filter.mp hb).2 p hp).symm)
    have h1 := Nat.mod_add_div a d
    have h2 := Nat.mod_add_div b d
    change a/d=b/d at he
    rw [hh,he] at h1
    omega

def allowed (U : Finset P) {q : P→ℕ} (fixed : ∀ p, Fin (q p)) (p : P) : Finset (Fin (q p)) :=
  if p∈U then {fixed p} else univ

set_option maxHeartbeats 2000000 in
theorem conditioned_choices_product (q : P→ℕ) (hq : ∀ p,0<q p)
    (I U : Finset P) (fixed : ∀ p,Fin (q p)) (x : Fin 1→ℕ) :
    ∏ p : P, (positionChoices q (allowed U fixed) (fun _ => I) x p).card =
      if ∀ p∈I∩U,x 0 % q p=(fixed p).val then ∏ p∈univ\I,((allowed U fixed) p).card else 0 := by
  classical
  by_cases hx : ∀ p∈I∩U,x 0 % q p=(fixed p).val
  · rw [ite_eq_left hx]
    calc
      _ = ∏ p : P, if p∈I then 1 else ((allowed U fixed) p).card := by
        apply prod_congr rfl
        intro p _
        by_cases hp : p∈I
        · rw [used_choices_card _ _ _ _ _ ⟨0,hp⟩,ite_eq_left hp]
          apply ite_eq_left
          by_cases hu : p∈U
          · refine ⟨fixed p,by simp [allowed,hu],?_⟩
            intro j _
            have hj : j=0 := Subsingleton.elim _ _
            rw [hj]
            exact hx p (mem_inter.mpr ⟨hp,hu⟩)
          · refine ⟨⟨x 0%q p,Nat.mod_lt _ (hq p)⟩,by simp [allowed,hu],?_⟩
            intro j _
            have hj : j=0 := Subsingleton.elim _ _
            subst j
            rfl
        · rw [unused_choices _ _ _ _ _ (fun _ => hp),ite_eq_right hp]
      _ = ∏ p : P, if p∉I then ((allowed U fixed) p).card else 1 := by
        apply prod_congr rfl
        intro p _
        by_cases hp : p∈I <;> simp [hp]
      _ = ∏ p∈univ.filter (fun p=>p∉I),((allowed U fixed) p).card := (prod_filter _ _).symm
      _ = _ := by congr 1; ext p; simp
  · rw [ite_eq_right hx]
    push Not at hx
    obtain ⟨p,hp,hn⟩ := hx
    apply prod_eq_zero (mem_univ p)
    rw [used_choices_card _ _ _ _ _ ⟨0,(mem_inter.mp hp).1⟩]
    apply ite_eq_right
    rintro ⟨a,ha,ha'⟩
    have he : a=fixed p := by simpa [allowed,(mem_inter.mp hp).2] using ha
    subst a
    exact hn (ha' 0 (mem_inter.mp hp).1)

set_option maxHeartbeats 2000000 in
theorem conditional_column_raw (S : Finset ℕ) (q : P→ℕ) (hq : ∀ p,0<q p)
    (I U : Finset P) (fixed : ∀ p,Fin (q p)) :
    ∑ ω ∈ Fintype.piFinset (allowed U fixed),(hitPositions S q I ω).card =
      (hitPositions S q (I∩U) fixed).card * ∏ p∈univ\I,((allowed U fixed) p).card := by
  classical
  let A := allowed U fixed
  let R := hitPositions S q (I∩U) fixed
  let T := Fintype.piFinset (fun _ : Fin 1 => S)
  have hraw := joint_raw_moment 1 S q (allowed U fixed) (fun _ => I)
  simp only [Fin.prod_univ_one,conditioned_choices_product q hq I U fixed] at hraw
  have hfilt : ((T.filter fun x => ∀ p∈I∩U,x 0 % q p=(fixed p).val)).card = R.card := by
    have h := position_product S q (fun _ : Fin 1 => I∩U) fixed
    simp only [Fin.prod_univ_one] at h
    rw [h]
    congr 1
    ext x
    simp only [mem_filter,T]
    constructor
    · rintro ⟨ht,hp⟩
      refine ⟨ht,fun j p hp' => ?_⟩
      have hj : j=0 := Subsingleton.elim _ _
      rw [hj]
      exact hp p hp'
    · exact fun h => ⟨h.1,h.2 0⟩
  rw [← sum_filter,sum_const,nsmul_eq_mul,hfilt] at hraw
  exact hraw

set_option maxHeartbeats 2000000 in
theorem conditional_column_expectation (S : Finset ℕ) (q : P→ℕ) (hq : ∀ p,0<q p)
    (I U : Finset P) (fixed : ∀ p,Fin (q p)) :
    (∑ ω ∈ Fintype.piFinset (allowed U fixed), ((hitPositions S q I ω).card:ℝ))/
      ((Fintype.piFinset (allowed U fixed)).card:ℝ) =
    ((hitPositions S q (I∩U) fixed).card:ℝ)/(∏ p∈I\U,(q p:ℝ)) := by
  classical
  let A := allowed U fixed
  let R := hitPositions S q (I∩U) fixed
  let C := fun p : P => ((A p).card:ℝ)
  let X := ∏ p∈univ\I,C p
  let Z := ∏ p∈I,C p
  have hn (p : P) : 0 < C p := by
    by_cases hu : p∈U
    · simp [C,A,allowed,hu]
    · simpa [C,A,allowed,hu] using (show (0:ℝ)<q p by exact_mod_cast hq p)
  have hX : X≠0 := (prod_pos (fun p _=>hn p)).ne'
  have hnumN : ∑ ω∈Fintype.piFinset A,(hitPositions S q I ω).card = R.card*∏ p∈univ\I,(A p).card := conditional_column_raw S q hq I U fixed
  have hnum : ∑ ω∈Fintype.piFinset A,((hitPositions S q I ω).card:ℝ) = (R.card:ℝ)*X := by
    simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_prod,X,C] using congrArg (fun k : ℕ => (k:ℝ)) hnumN
  have hden : ((Fintype.piFinset A).card:ℝ) = X*Z := by
    rw [Fintype.card_piFinset]
    simp only [Nat.cast_prod]
    exact (prod_sdiff (Finset.subset_univ I) : X*Z = ∏ p : P,C p).symm
  have hZ : Z = ∏ p∈I\U,(q p:ℝ) := by
    calc
      _ = ∏ p∈I, if p∉U then (q p:ℝ) else 1 := by
        apply prod_congr rfl
        intro p _
        by_cases hu : p∈U <;> simp [C,A,allowed,hu]
      _ = ∏ p∈I.filter (fun p=>p∉U),(q p:ℝ) := (prod_filter _ _).symm
      _ = _ := by congr 1; ext p; simp
  change (∑ ω∈Fintype.piFinset A,((hitPositions S q I ω).card:ℝ))/((Fintype.piFinset A).card:ℝ) = (R.card:ℝ)/(∏ p∈I\U,(q p:ℝ))
  rw [hnum,hden,← hZ,mul_comm (R.card:ℝ) X,mul_div_mul_left _ _ hX]
/-- The actual conditional per-column contribution bound at the beginning
of (1779). Layer sums and asymptotic uniformity are deliberately separate. -/
theorem conditional_column_bound (S : Finset ℕ) (Y : ℕ) (hS : ∀ a∈S,a ≤ Y)
    (q : P→ℕ) (hq : ∀ p,0<q p) (I U : Finset P) (fixed : ∀ p,Fin (q p))
    (hc : ∀ p∈I∩U,∀ r∈I∩U,p≠r → (q p).Coprime (q r)) :
    (∑ ω ∈ Fintype.piFinset (allowed U fixed), ((hitPositions S q I ω).card:ℝ))/((Fintype.piFinset (allowed U fixed)).card:ℝ) ≤ ((Y/(∏ p∈I∩U,q p)+1:ℕ):ℝ)/(∏ p∈I\U,(q p:ℝ)) := by
  rw [conditional_column_expectation S q hq I U fixed]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hit_progression_bound S Y hS (I∩U) q hc fixed
end
end JacobsthalQueue.ConditionedColumn









