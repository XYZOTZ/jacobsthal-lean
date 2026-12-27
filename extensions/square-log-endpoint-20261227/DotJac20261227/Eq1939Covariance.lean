import ConditionedColumn160
import ColumnExpectation160

/-! §175.1 low-overlap covariance. Fiber proof on the literal finite
residue arrays; shared primes are fixed before invoking independence. -/
open Finset
open scoped BigOperators
namespace DotJac20261227.Eq1939Covariance
noncomputable section
open JacobsthalQueue.ColumnJointMoments JacobsthalQueue.ConditionedColumn
open JacobsthalQueue.ColumnExpectation JacobsthalQueue.ProductIndependence160
variable {P : Type*} [Fintype P] [DecidableEq P]

def fixOn {q : P→ℕ} (U : Finset P) (fixed ω : ∀p,Fin (q p)) : ∀p,Fin (q p) :=
  fun p => if p∈U then fixed p else ω p

theorem self_fix {q : P→ℕ} (U : Finset P) (fixed ω : ∀p,Fin (q p))
    (hω : ω∈Fintype.piFinset (allowed U fixed)) :
    fixOn U fixed ω = ω := by
  funext p
  by_cases hp : p∈U
  · have h := Fintype.mem_piFinset.mp hω p
    have he : ω p = fixed p := by simpa [allowed,hp] using h
    simp [fixOn,hp,he]
  · simp [fixOn,hp]

theorem conditioned_pair {q : P→ℕ} (S : Finset ℕ) (I J : Finset P)
    (fixed : ∀p,Fin (q p)) (a b A B : ℝ) :
    let Q:= Fintype.piFinset (allowed (I∩J) fixed)
    let f:= fun ω => a*((hitPositions S q I ω).card:ℝ)-A
    let g:= fun ω => b*((hitPositions S q J ω).card:ℝ)-B
    (Q.card:ℝ)*(∑ω∈Q,f ω*g ω) =
      (∑ω∈Q,f ω)*(∑ω∈Q,g ω) := by
  dsimp only
  classical
  let U:=I∩J
  let Q:=Fintype.piFinset (allowed U fixed)
  let f:= fun ω => a*((hitPositions S q I ω).card:ℝ)-A
  let g:= fun ω => b*((hitPositions S q J ω).card:ℝ)-B
  let fr:=fun ω => f (fixOn U fixed ω)
  let gr:=fun ω => g (fixOn U fixed ω)
  have hf : depends (I\U) fr := by
    intro ω η h
    unfold fr f
    apply congrArg (fun (x:ℝ)=>a*x-A)
    apply hit_depends S I
    intro p hp
    by_cases hu : p∈U
    · simp [fixOn,hu]
    · simpa [fixOn,hu] using h p (mem_sdiff.mpr ⟨hp,hu⟩)
  have hg : depends (univ\(I\U)) gr := by
    intro ω η h
    unfold gr g
    apply congrArg (fun (x:ℝ)=>b*x-B)
    apply hit_depends S J
    intro p hp
    by_cases hu : p∈U
    · simp [fixOn,hu]
    · have hi : p∉I := fun hi=>hu (mem_inter.mpr ⟨hi,hp⟩)
      simpa [fixOn,hu] using h p (mem_sdiff.mpr ⟨mem_univ _,fun hn=>(hi (mem_sdiff.mp hn).1)⟩)
  have hv := independent_product (allowed U fixed) (I\U) fr gr hf hg
  have hfr (ω) (hω:ω∈Q) : fr ω=f ω := congrArg f (self_fix U fixed ω hω)
  have hgr (ω) (hω:ω∈Q) : gr ω=g ω := congrArg g (self_fix U fixed ω hω)
  change (Q.card:ℝ)*(∑ω∈Q,f ω*g ω)=(∑ω∈Q,f ω)*(∑ω∈Q,g ω)
  change (Q.card:ℝ)*(∑ω∈Q,fr ω*gr ω)=(∑ω∈Q,fr ω)*(∑ω∈Q,gr ω) at hv
  rw [sum_congr rfl (fun ω hw=>by rw [hfr ω hw,hgr ω hw]),sum_congr rfl hfr,sum_congr rfl hgr] at hv
  exact hv

theorem allowed_symm {q : P→ℕ} (U : Finset P) (ω η : ∀p,Fin (q p)) :
    ω∈Fintype.piFinset (allowed U η) ↔ η∈Fintype.piFinset (allowed U ω) := by
  simp only [Fintype.mem_piFinset,allowed]
  constructor <;> intro h p
  all_goals
    specialize h p
    split_ifs at h ⊢
    · simpa only [mem_singleton] using (mem_singleton.mp h).symm
    · exact mem_univ _

theorem allowed_size {q : P→ℕ} (U : Finset P) (fixed : ∀p, Fin (q p)) :
    (Fintype.piFinset (allowed U fixed)).card=∏p∈univ\U,q p := by
  rw [Fintype.card_piFinset]
  calc
    _ = ∏p:P,if p∉U then q p else 1 := by
      apply prod_congr rfl
      intro p _
      by_cases hp : p∈U <;> simp [allowed,hp]
    _ = ∏p∈univ.filter (fun p => p∉U),q p := (Finset.prod_filter _ _).symm
    _ = _ := by congr 1; ext p; simp

/-- Averaging a conditional bound over every fixed full-state vector
counts each actual state exactly the same positive number of times. -/
theorem rectangle_average {q : P→ℕ} (hq : ∀p,0<q p) (U : Finset P) (F : (∀p,Fin (q p))→ℝ)
    (C : ℝ) (h : ∀fixed, |∑ω∈Fintype.piFinset (allowed U fixed),F ω| ≤
      ((Fintype.piFinset (allowed U fixed)).card:ℝ)*C) :
    |∑ω∈assignments q,F ω| ≤ ((assignments q).card:ℝ)*C := by
  classical
  let Q:=assignments q
  let c:ℝ:=∏p∈univ\U,(q p:ℝ)
  have hc : 0<c := prod_pos (fun p _=>by exact_mod_cast hq p)
  have hcard (fixed : ∀p,Fin (q p)) : ((Fintype.piFinset (allowed U fixed)).card:ℝ)=c := by
    simp only [allowed_size,Nat.cast_prod,c]
  have hQ : Q=univ := by ext; simp [Q,assignments]
  have hfib (fixed : ∀p,Fin (q p)) :
      Q.filter (fun ω=>ω∈Fintype.piFinset (allowed U fixed)) =
      Fintype.piFinset (allowed U fixed) := by ext; simp [hQ]
  have hh : ∑fixed∈Q,∑ω∈Fintype.piFinset (allowed U fixed),F ω =
      c*(∑ω∈Q,F ω) := by
    calc
      _ = ∑fixed∈Q,∑ω∈Q,if ω∈Fintype.piFinset (allowed U fixed) then F ω else 0 := by
        apply sum_congr rfl
        intro fixed _
        rw [← sum_filter,hfib]
      _ = ∑ω∈Q,∑fixed∈Q,if ω∈Fintype.piFinset (allowed U fixed) then F ω else 0 := sum_comm
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro ω _
        rw [← sum_filter]
        have ho : Q.filter (fun fixed=>ω∈Fintype.piFinset (allowed U fixed))=
            Fintype.piFinset (allowed U ω) := by
          ext fixed
          simp only [mem_filter,hQ,mem_univ,true_and]
          exact allowed_symm U ω fixed
        rw [ho,sum_const,nsmul_eq_mul,hcard]
  have hi : |c*(∑ω∈Q,F ω)| ≤ c*((Q.card:ℝ)*C) := by
    rw [← hh]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑_fixed∈Q,c*C := sum_le_sum (fun fixed _=>by have hf:=h fixed; rw [hcard] at hf; exact hf)
      _ = _ := by simp only [sum_const,nsmul_eq_mul];ring
  rw [abs_mul,abs_of_pos hc] at hi
  exact le_of_mul_le_mul_left hi hc

theorem rectangle_average_upper {q : P→ℕ} (hq : ∀p,0<q p) (U : Finset P) (F : (∀p,Fin (q p))→ℝ)
    (C : ℝ) (h : ∀fixed, ∑ω∈Fintype.piFinset (allowed U fixed),F ω ≤
      ((Fintype.piFinset (allowed U fixed)).card:ℝ)*C) :
    ∑ω∈assignments q,F ω ≤ ((assignments q).card:ℝ)*C := by
  classical
  let Q:=assignments q
  let c:ℝ:=∏p∈univ\U,(q p:ℝ)
  have hc : 0<c := prod_pos (fun p _=>by exact_mod_cast hq p)
  have hcard (fixed : ∀p,Fin (q p)) : ((Fintype.piFinset (allowed U fixed)).card:ℝ)=c := by
    simp only [allowed_size,Nat.cast_prod,c]
  have hQ : Q=univ := by ext; simp [Q,assignments]
  have hfib (fixed : ∀p,Fin (q p)) :
      Q.filter (fun ω=>ω∈Fintype.piFinset (allowed U fixed)) =
      Fintype.piFinset (allowed U fixed) := by ext; simp [hQ]
  have hh : ∑fixed∈Q,∑ω∈Fintype.piFinset (allowed U fixed),F ω =
      c*(∑ω∈Q,F ω) := by
    calc
      _ = ∑fixed∈Q,∑ω∈Q,if ω∈Fintype.piFinset (allowed U fixed) then F ω else 0 := by
        apply sum_congr rfl
        intro fixed _
        rw [← sum_filter,hfib]
      _ = ∑ω∈Q,∑fixed∈Q,if ω∈Fintype.piFinset (allowed U fixed) then F ω else 0 := sum_comm
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro ω _
        rw [← sum_filter]
        have ho : Q.filter (fun fixed=>ω∈Fintype.piFinset (allowed U fixed))=
            Fintype.piFinset (allowed U ω) := by
          ext fixed
          simp only [mem_filter,hQ,mem_univ,true_and]
          exact allowed_symm U ω fixed
        rw [ho,sum_const,nsmul_eq_mul,hcard]
  have hi : c*(∑ω∈Q,F ω) ≤ c*((Q.card:ℝ)*C) := by
    rw [← hh]
    calc
      _ ≤ ∑_fixed∈Q,c*C := sum_le_sum (fun fixed _=>by have hf:=h fixed; rw [hcard] at hf; exact hf)
      _ = _ := by simp only [sum_const,nsmul_eq_mul];ring
  exact le_of_mul_le_mul_left hi hc

end
end DotJac20261227.Eq1939Covariance
#print axioms DotJac20261227.Eq1939Covariance.conditioned_pair
#print axioms DotJac20261227.Eq1939Covariance.rectangle_average
#print axioms DotJac20261227.Eq1939Covariance.rectangle_average_upper