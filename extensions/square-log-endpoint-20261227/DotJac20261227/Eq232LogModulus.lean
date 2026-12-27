import DotJac20261227.Eq1962ActualSplit

open Finset
open scoped BigOperators
namespace DotJac20261227.Eq232LogModulus
noncomputable section
open DotJac20261227.Eq1962ActualSplit DotJac20261227.Eq1962ActualResidues
set_option maxHeartbeats 5000000
variable {P : Type*} [Fintype P] [LinearOrder P]

omit [LinearOrder P] in
/-- The distinct prime support of all selected layers has log modulus
bounded by the sum of group budgets, even when a prime appears repeatedly.
This is the actual algebraic step in (1932), not an independent assumption
on the number of selected columns. -/
theorem selected_log {m G : ℕ} (v : ℝ) (hv : 6≤v) (hm : (m:ℝ)≤8*v+1) (hG : (G:ℝ)≤v+4)
    (q : P→ℕ) (hq : ∀p,0<q p) (τ : P→ℝ) (hτ : ∀p,0≤τ p)
    (D : Fin m→Finset P) (g : P→Fin G) (hcover : ∀p,∃i,p∈D i)
    (hRate : ∀p,Real.log (q p:ℝ)=(Real.exp v/v^12)*τ p)
    (hgood : ∀i j,∑p∈(D i).filter (fun p=>g p=j),τ p≤3) :
    Real.log (T1 q:ℝ)≤54*Real.exp v/v^10 := by
  classical
  have hq' : ∀p,0<(q p:ℝ) := fun p=>by exact_mod_cast hq p
  have hsum : ∑p:P,τ p≤∑i:Fin m,∑p∈D i,τ p := by
    calc
      _ ≤ ∑p:P,∑i:Fin m,if p∈D i then τ p else 0 := by
        apply sum_le_sum
        intro p _
        obtain ⟨i,hi⟩:=hcover p
        have h:=single_le_sum (s:=univ) (f:=fun j : Fin m=>if p∈D j then τ p else 0)
          (fun j _=>by split_ifs;exact hτ p;exact le_rfl) (mem_univ i)
        simpa [hi] using h
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [←sum_filter]
        congr 1
        ext p
        simp
  have hrow (i : Fin m) : ∑p∈D i,τ p≤(G:ℝ)*3 := by
    calc
      _ = ∑j : Fin G,∑p∈(D i).filter (fun p=>g p=j),τ p := (sum_fiberwise_of_maps_to (fun _ _=>mem_univ _) _).symm
      _ ≤ ∑_j : Fin G,(3:ℝ) := sum_le_sum (fun j _=>hgood i j)
      _ = _ := by simp
  have hbudget : ∑p:P,τ p≤54*v^2 := by
    apply hsum.trans
    calc
      _ ≤ ∑_i : Fin m,(G:ℝ)*3 := sum_le_sum (fun i _=>hrow i)
      _ = (m:ℝ)*((G:ℝ)*3) := by simp
      _ ≤ _ := by
        have h1 : (m:ℝ)≤9*v := by linarith
        have h2 : (G:ℝ)≤2*v := by linarith
        have h3 := mul_le_mul h1 h2 (Nat.cast_nonneg G) (show 0≤9*v by positivity)
        nlinarith only [h3]
  have hV : 0<v := by linarith
  unfold T1
  push_cast
  rw [Real.log_prod (fun p _=>(hq' p).ne')]
  simp_rw [hRate,←mul_sum]
  apply (mul_le_mul_of_nonneg_left hbudget (by positivity)).trans_eq
  field_simp

/-- Elementary small-prime support bound. No prime-number asymptotic
is needed: count every integer below w0 and use log t≤v. -/
theorem small_log (v : ℝ) (hv : 6≤v) (A : Finset ℕ)
    (hA : ∀t∈A,t.Prime ∧ (t:ℝ)≤Real.exp v/v^12) :
    Real.log (T0 A:ℝ)≤Real.exp v/v^10 := by
  classical
  have vp : 0<v := by linarith
  have hcard : (A.card:ℝ)≤Real.exp v/v^12 := by
    let B:=Finset.Icc 1 (⌊Real.exp v/v^12⌋₊)
    have hs : A⊆B := by
      intro t ht
      rw [mem_Icc]
      exact ⟨(hA t ht).1.one_le,(Nat.le_floor_iff (by positivity)).mpr (hA t ht).2⟩
    have hc : (A.card:ℝ)≤(B.card:ℝ) := by exact_mod_cast card_le_card hs
    have hb : (B.card:ℝ)=(⌊Real.exp v/v^12⌋₊:ℕ) := by simp [B,Nat.card_Icc]
    rw [hb] at hc
    exact hc.trans (Nat.floor_le (by positivity))
  have hlog (t : ℕ) (ht : t∈A) : Real.log (t:ℝ)≤v := by
    have h1 : (t:ℝ)≤Real.exp v := (hA t ht).2.trans (div_le_self (Real.exp_pos _).le (one_le_pow₀ (show 1≤v by linarith)))
    have hpos : 0<(t:ℝ) := by exact_mod_cast (hA t ht).1.pos
    exact (Real.strictMonoOn_log.monotoneOn hpos (Real.exp_pos _) h1).trans_eq (Real.log_exp _)
  rw [T0_eq]
  push_cast
  rw [Real.log_prod (fun t ht=>by exact_mod_cast (hA t ht).1.ne_zero)]
  calc
    _ ≤ ∑_t∈A,v := sum_le_sum hlog
    _ = (A.card:ℝ)*v := by simp
    _ ≤ Real.exp v/v^12*v := mul_le_mul_of_nonneg_right hcard vp.le
    _ ≤ _ := by
      apply (le_div_iff₀ (pow_pos vp 10)).mpr
      rw [show (Real.exp v/v^12)*v*v^10=Real.exp v/v by field_simp]
      exact div_le_self (Real.exp_pos _).le (by linarith)

omit [LinearOrder P] in
/-- In (1959) either divisibility component may mix small and large
primes; their product is M0 by the verified partition identity. -/
theorem actual_modulus_bound {m G : ℕ} (v : ℝ) (hv : 6≤v) (hm : (m:ℝ)≤8*v+1) (hG : (G:ℝ)≤v+4)
    (A : Finset ℕ) (hA : ∀t∈A,t.Prime ∧ (t:ℝ)≤Real.exp v/v^12)
    (q : P→ℕ) (hq : ∀p,0<q p) (τ : P→ℝ) (hτ : ∀p,0≤τ p)
    (D : Fin m→Finset P) (g : P→Fin G) (hcover : ∀p,∃i,p∈D i)
    (hRate : ∀p,Real.log (q p:ℝ)=(Real.exp v/v^12)*τ p)
    (hgood : ∀i j,∑p∈(D i).filter (fun p=>g p=j),τ p≤3) (H : ℕ) :
    Real.log ((sourceT0 A q H*sourceT1 A q H:ℕ):ℝ)≤55*Real.exp v/v^10 := by
  have h0 : 0<T0 A := prod_pos (fun t _=>(hA t.val t.property).1.pos)
  have h1 : 0<T1 q := prod_pos (fun p _=>hq p)
  have hp0 : (T0 A:ℝ)≠0 := by exact_mod_cast h0.ne'
  have hp1 : (T1 q:ℝ)≠0 := by exact_mod_cast h1.ne'
  rw [source_product,Nat.cast_mul,Real.log_mul hp0 hp1]
  apply (add_le_add (small_log v hv A hA) (selected_log v hv hm hG q hq τ hτ D g hcover hRate hgood)).trans_eq
  ring

end
end DotJac20261227.Eq232LogModulus
#print axioms DotJac20261227.Eq232LogModulus.selected_log
#print axioms DotJac20261227.Eq232LogModulus.small_log
#print axioms DotJac20261227.Eq232LogModulus.actual_modulus_bound