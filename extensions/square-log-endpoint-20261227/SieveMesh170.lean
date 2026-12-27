import SignedCell170
open Real Set MeasureTheory Filter Topology
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open BuchstabBridge LinearSieveFunctions
namespace JacobsthalQueue.Cell
noncomputable section

def productV (S : Finset ℕ) : ℝ := ∏ q∈S, (1-1/(q:ℝ))
def beta (E v : ℝ) (S : Finset ℕ) : ℝ := 1/(E*v*productV S)

theorem product_pos {S : Finset ℕ} (h : ∀ q∈S,Nat.Prime q) : 0<productV S := by
  apply Finset.prod_pos
  intro q hq
  have hn := (h q hq).one_lt
  have hr : (1:ℝ)<(q:ℝ) := by exact_mod_cast hn
  exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans hr)).mpr hr)

theorem actual_next {S : Finset ℕ} {p : ℕ} {E v : ℝ} (hE : 0<E) (hv : 0<v)
    (hh : ∀ q∈S,Nat.Prime q) (hp : Nat.Prime p) (hf : p∉S) :
    beta E v (insert p S)=next (beta E v S) (p:ℝ) := by
  have hS := product_pos hh
  have h : (1:ℝ)<(p:ℝ) := by exact_mod_cast hp.one_lt
  have hp0 := zero_lt_one.trans h
  simp only [beta,next,productV,Finset.prod_insert hf]
  unfold productV at hS
  field_simp [hE.ne',hv.ne',hp0.ne',hS.ne',(sub_pos.mpr h).ne',show (1:ℝ)-1/(p:ℝ)≠0 from
    (sub_pos.mpr ((div_lt_one hp0).mpr h)).ne'] <;> ring

/-- Every finite block of retained lower-parent prime cells: (1888). -/
theorem lower_mesh (n : ℕ) (p a child : ℕ→ℝ) (κ R : ℝ) (hk : 0≤κ)
    (data : ∀ j<n,0<a j ∧ 1<p j ∧ a (j+1)=next (a j) (p j) ∧
      a (j+1)<R ∧ R-a j≤child j) :
    0≤C κ extendedEven R (a 0)-(∑ j∈Finset.range n,C κ (F sieveA) (child j) (a j)/p j)-
      C κ extendedEven R (a n) := by
  simpa only [one_mul] using mesh_sum 1 (fun j => C κ extendedEven R (a j))
    (fun j => C κ (F sieveA) (child j) (a j)/p j) n (by
      intro j hj
      obtain ⟨ha,hp,hn,hr,hs⟩ := data j hj
      change 0≤1*(C κ extendedEven R (a j)-C κ (F sieveA) (child j) (a j)/p j-C κ extendedEven R (a (j+1)))
      rw [hn] at hr ⊢
      simpa only [one_mul] using retained_even ha hp hk hr hs)

/-- Upper cells may omit a child when its reference integral is zero. -/
theorem upper_mesh (n : ℕ) (p a child : ℕ→ℝ) (keep : ℕ→Bool) (κ R : ℝ) (hk : 0≤κ) (hR : 0<R)
    (data : ∀ j<n,0<a j ∧ 1<p j ∧ a (j+1)=next (a j) (p j) ∧
      (keep j=true → R-a j≤child j) ∧ (keep j=false → R≤3*a j)) :
    C κ (F sieveA) R (a 0)-(∑ j∈Finset.range n,if keep j then C κ (f sieveA) (child j) (a j)/p j else 0)-
      C κ (F sieveA) R (a n)≤0 := by
  simpa only [neg_one_mul,neg_nonneg] using mesh_sum (-1) (fun j => C κ (F sieveA) R (a j))
    (fun j => if keep j then C κ (f sieveA) (child j) (a j)/p j else 0) n (by
      intro j hj
      obtain ⟨ha,hp,hn,hs,ht⟩ := data j hj
      change 0≤(-1)*(C κ (F sieveA) R (a j)-(if keep j then C κ (f sieveA) (child j) (a j)/p j else 0)-C κ (F sieveA) R (a (j+1)))
      rw [hn]
      cases hh : keep j with
      | true => simpa [hh] using retained_odd ha hp hk hR (hs hh)
      | false => simp [hh,omitted_odd (κ:=κ) ha hp hR (ht hh)])
end
end JacobsthalQueue.Cell
