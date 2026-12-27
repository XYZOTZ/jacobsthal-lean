import FlowTail
open Real Set MeasureTheory
namespace JacobsthalQueue.Flow
noncomputable section

/-- Global envelope, including the finite initial range: it gives absolute
convergence for every polynomial weight used in §158.2. -/
theorem uniform_exp_envelope {F : Pair} {D K : ℝ} (hD : 1≤D) (hK : 0≤K) (hf : PairCont F)
    (fixed : ∀ i r x, x∈Icc 1 D → F i r x=step F i r x)
    (bounded : ∀ i r x, x∈Icc 1 D → |F i r x|≤K) :
    ∃ a C : ℝ, 0<a ∧ 0<C ∧ ∀ b∈Icc 1 D, ∀ i r, |F i r b-1/b| ≤ C*exp (-a*r) := by
  have hD0 : 0<D := by linarith

  have hlog : 0 < log (2:ℝ) := log_pos (by norm_num)
  let a := log 2/D
  let C := (K+1)*D^2*exp (4*log 2)
  have ha : 0<a := by dsimp [a]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨a,C,ha,hC,?_⟩
  intro b hb i r
  have hb0 : 0<b := zero_lt_one.trans_le hb.1
  let n := ⌊r/D-3⌋₊
  have hfloor : r/D-4 ≤ (n:ℝ) := by linarith [Nat.lt_floor_add_one (r/D-3)]
  have hh : |F i r b-1/b| ≤ ((K+1)*(1/2:ℝ)^n)*b^2 := by
    by_cases hz : 0≤r/D-3
    · have hd : ((n:ℝ)+3)*D≤r := (le_div_iff₀ hD0).mp (by
        dsimp [n]; linarith [Nat.floor_le hz])
      have ht := deep_tail hD hK hf fixed bounded 1 n i hd hb
      norm_num [flat,max_eq_right hb.1] at ht ⊢
      exact ht
    · have hn : n=0 := Nat.floor_eq_zero.mpr (by linarith)
      have hflat : |1/b|≤1 := by
        rw [abs_of_pos (by positivity : 0<1/b),div_le_iff₀ hb0,one_mul]; exact hb.1
      have ht := (abs_sub _ _).trans (add_le_add (bounded i r b hb) hflat)
      rw [hn,pow_zero,mul_one]
      exact ht.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hb.1))
  have hExp : (1/2:ℝ)^n = exp ((n:ℝ)*(-log 2)) := by
    rw [exp_nat_mul,exp_neg,exp_log (by norm_num : (0:ℝ)<2)]; norm_num
  have he : (1/2:ℝ)^n ≤ exp (4*log 2)*exp (-a*r) := by
    rw [hExp,←exp_add,exp_le_exp]
    have eq : -a*r = -(log 2)*(r/D) := by dsimp [a]; ring
    rw [eq]
    nlinarith [mul_nonneg hlog.le (sub_nonneg.mpr hfloor)]
  calc
    _ ≤ ((K+1)*(1/2:ℝ)^n)*b^2 := hh
    _ ≤ ((K+1)*(exp (4*log 2)*exp (-a*r)))*b^2 := by gcongr
    _ ≤ ((K+1)*(exp (4*log 2)*exp (-a*r)))*D^2 := by gcongr; exact hb.2
    _ = _ := by dsimp [C]; ring
end
end JacobsthalQueue.Flow
