import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace DotJac20261227.Eq1916CompactCuts
open Filter Set
noncomputable section

/-- Deterministic crossing: a compact arrival must occur *inside* the
specified log-radius band of every finite path crossing it. Endpoint
overshoot is paid only once. No conditioning on terminal arrival. -/
theorem compact_crossing {N:ℕ} (u t:ℕ→ℝ) {L H T M:ℝ}
    (hT:0<T) (hstart:H≤u 0) (hfinal:u N<L)
    (hwidth:M+(N:ℝ)/T < H-L) (hM:0≤M)
    (hall:∀ j<N, u j-u (j+1)≤M)
    (hbig:∀ j<N, T<t j → u j-u (j+1)≤1/T) :
    ∃ j<N,L≤u (j+1) ∧ u (j+1)≤H ∧ t j≤T := by
  by_contra! hnot
  have hi : ∀ k:ℕ,k≤N → H-(k:ℝ)/T≤u k := by
    intro k
    induction k with
    | zero => intro _; simpa using hstart
    | succ j ih =>
      intro hj
      have hjN:j<N:=hj
      have hj' := ih hjN.le
      have hjg := hall j hjN
      have hN : (j:ℝ)/T≤(N:ℝ)/T:=
        div_le_div_of_nonneg_right (by exact_mod_cast hjN.le) hT.le
      have hl:L≤u (j+1):=by linarith
      by_cases hu:u (j+1)≤H
      · have hs := hbig j hjN (hnot j hjN hl hu)
        push_cast
        rw [add_div]
        linarith
      · have hnon:0≤(↑(j+1):ℝ)/T:=by positivity
        simpa only [Nat.succ_eq_add_one] using (show H-(↑(j+1):ℝ)/T≤u (j+1) by linarith)
  have := hi N le_rfl
  linarith

/-- Exact physical log drop (not a discrete-time surrogate). -/
theorem physical_drop {r t:ℝ} (hr:0<r) (ht:0<t) :
    Real.log r-Real.log (r*t/(t+1))=Real.log (1+1/t) := by
  have hd:0<t+1:=by linarith
  rw [Real.log_div (mul_pos hr ht).ne' hd.ne',Real.log_mul hr.ne' ht.ne']
  have he:1+1/t=(t+1)/t:=by field_simp
  rw [he,Real.log_div hd.ne' ht.ne']
  ring

/-- In exact (1910) variables r_j=r_(j-1)t_j/(t_j+1), compact
crossing for either parity. Only t >= 1/2 is used, hence it covers the
permitted first root step below 1. -/
theorem physical_compact_crossing {N:ℕ} (r t:ℕ→ℝ) {lo hi T:ℝ}
    (hr:∀j≤N,0<r j) (ht:∀j<N,1/2≤t j)
    (hstep:∀j<N,r (j+1)=r j*t j/(t j+1))
    (hT:0<T) (hlo:0<lo) (hhi:0<hi) (hstart:hi≤r 0) (hfinal:r N<lo)
    (hwidth:2+(N:ℝ)/T<Real.log hi-Real.log lo) :
    ∃ j<N,lo≤r (j+1) ∧ r (j+1)≤hi ∧ t j≤T := by
  have dh (j:ℕ) (hj:j<N) : Real.log (r j)-Real.log (r (j+1)) ≤ 1/t j := by
    have hp:0<t j:=by linarith [ht j hj]
    rw [hstep j hj, physical_drop (hr j hj.le) hp]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0<1+1/t j)]
  obtain ⟨j,hj,hl,hu,hc⟩:=compact_crossing (N:=N) (fun i => Real.log (r i)) t hT
    (Real.log_le_log hhi hstart) (Real.log_lt_log (hr N le_rfl) hfinal) hwidth (by norm_num)
    (fun j hj => (dh j hj).trans (by
      apply (div_le_iff₀ (show 0<t j by linarith [ht j hj])).mpr
      linarith [ht j hj])) (fun j hj hb => (dh j hj).trans (one_div_le_one_div_of_le hT hb.le))
  exact ⟨j,hj,(Real.log_le_log_iff hlo (hr (j+1) hj)).mp hl,
    (Real.log_le_log_iff (hr (j+1) hj) hhi).mp hu,hc⟩
end
end DotJac20261227.Eq1916CompactCuts