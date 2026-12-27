import DotJac20261227.DayThinEarlyRates230
import DotJac20261227.DayEarlySplit230

open Real Filter Finset
open scoped Topology BigOperators
namespace DotJac20261227.DayThinEarlyDeviation230
open DotJac20261227.DayEarlyTruncScalar230
open DotJac20261227.DayEarlySplit230 DotJac20261227.DayThinEarlyRates230
noncomputable section
open Classical

/-- A true early-truncating path necessarily contains a bad suffix
ending at its actual compact band split. The rate budget is the actual
sum, not an abstract failure assumption. -/
theorem early_terminal_deviation {δ lam μ ε:ℝ}
    (hδ:0  <  δ) (hδ1:δ  <  1) (hε:0  <  ε) (hεd:2*ε  <  δ) (hμ:0  <  μ)
    (hSlack:μ*lam+5*ε  <  δ-δ^2/2) :
    ∀ᶠ v:ℝ in atTop,∀ (n:ℕ) (L c:ℕ→ℝ),
      (n:ℝ) ≤ 9*v →
      δ*v-1 ≤ L 0 → L 0 ≤ δ*v+3*log v → L n ≤ ε*v →
      (∀j  <  n,0 ≤ L j-L (j+1) ∧ L j-L (j+1) ≤ 71/100) →
      (∀j  <  n,0 ≤ c j) →
      (∀j  <  n,0 ≤ L j → weightAt v (L j)-1/v^3 ≤ c j) →
      (∑j∈range n,c j)  <  lam*v+2*(v/sqrt (log v)) →
      ∃j  <  n,ε*v ≤ L (j+1) ∧ L (j+1) ≤ 2*ε*v ∧
        ε/20 ≤ L j-L (j+1) ∧
        ∃k ≤ j+1,L k-L (j+1) > μ*((j+1-k:ℕ):ℝ)+ε*v := by
  filter_upwards [quadrature_slack hδ hδ1 hε hεd hμ hSlack,
    eventually_ge_atTop (10:ℝ),eventually_ge_atTop (2/ε),
    eventually_ge_atTop (1/(δ-2*ε))] with v hquad hv hvε hvδ
  intro n L c hn hL0 hLu hLn hstep hc hrate hC
  have hv0:0  <  v:=by linarith
  have hεv:2 ≤ ε*v:=by
    have :=(div_le_iff₀ hε).mp hvε
    linarith
  have hstart:2*ε*v ≤ L 0:=by
    have h1:1 ≤ v*(δ-2*ε):=(div_le_iff₀ (sub_pos.mpr hεd)).mp hvδ
    nlinarith only [h1,hL0]
  obtain ⟨j,hjn,hlo,hhi,hdrop⟩:=band_drop n v ε L hv0 hε hεv hn hstart hLn hstep
  let m:=j+1
  have hm:m ≤ n:=by omega
  have hmn:(m:ℝ) ≤ 9*v:=(by exact_mod_cast hm : (m:ℝ) ≤ (n:ℝ)).trans hn
  have hanti (i k:ℕ) (hik:i ≤ k) (hkn:k ≤ n):L k ≤ L i:=by
    induction k with
    | zero=>
      have hi:i=0:=by omega
      simp [hi]
    | succ k ih=>
      by_cases he:i=k+1
      · subst i;exact le_rfl
      · have hi:i ≤ k:=by omega
        have hh:=ih hi (by omega)
        exact (sub_nonneg.mp (hstep k (by omega)).1).trans hh
  obtain ⟨hweights,hqnum,hslack⟩:=hquad (L 0) (L m) hL0 hLu hlo hhi
  let Q:=fun i=>weightAt v (L i)
  let d:=fun i=>L i-L (i+1)
  have hQ:∀i < m,0 ≤ Q i ∧ Q i ≤ 1:=by
    intro i hi
    exact hweights _ (hanti i m hi.le hm) (hanti 0 i (Nat.zero_le _) (hi.le.trans hm))
  have hQmono:∀i k:ℕ,i ≤ k→k < m→Q i ≤ Q k:=by
    intro i k hik hk
    have hh:=hanti i k hik (hk.le.trans hm)
    dsimp [Q,weightAt]
    have hh' := div_le_div_of_nonneg_right (show 13*log v+L k ≤ 13*log v+L i by linarith) hv0.le
    linarith
  have hquadnum : (δ-δ^2/2-3*ε)*v ≤ ∑i∈range m,Q i*d i:=
    hqnum.trans (bounded_quadrature_error m v L hv0 hmn
      (fun k hk=>hstep k (hk.trans_le hm)))
  have hrateSum:(∑i∈range m,Q i)-1 ≤ ∑i∈range m,c i:=by
    have hsum:(∑i∈range m,(Q i-1/v^3)) ≤ ∑i∈range m,c i:=by
      apply sum_le_sum
      intro i hi
      have him:=mem_range.mp hi
      have hL:0 ≤ L i:=le_trans (by linarith only [hlo,hεv]) (hanti i m him.le hm)
      exact hrate i (him.trans_le hm) hL
    rw [sum_sub_distrib] at hsum
    simp only [sum_const,card_range,nsmul_eq_mul] at hsum
    have herr:(m:ℝ)*(1/v^3) ≤ 1:=by
      rw [mul_one_div]
      apply (div_le_iff₀ (pow_pos hv0 3)).mpr
      have h9:9 ≤ v^2:=by nlinarith only [hv]
      exact hmn.trans (by nlinarith only [mul_le_mul_of_nonneg_right h9 hv0.le])
    linarith only [hsum,herr]
  have hCprefix : (∑i∈range m,c i) ≤ ∑i∈range n,c i:=
    sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun i hi _=>hc i (mem_range.mp hi))
  refine ⟨j,hjn,hlo,hhi,hdrop,?_⟩
  by_contra! hgood
  have hs:∀k ≤ m,∑i∈range (m-k),(d (k+i)-μ) ≤ ε*v:=by
    intro k hk
    have he := telescoping (m-k) (fun i=>L (k+i))
    rw [sum_sub_distrib]
    simp only [sum_const,card_range,nsmul_eq_mul]
    change (∑i∈range (m-k),(L (k+i)-L (k+i+1)))-((m-k:ℕ):ℝ)*μ ≤ ε*v
    have he' : (∑i∈range (m-k),(L (k+i)-L (k+i+1)))=L k-L m:=by
      have hk0:k+(m-k)=m:=by omega
      simpa only [Nat.add_zero,←Nat.add_assoc,hk0] using he
    rw [he']
    linarith only [hgood k hk]
  have hbig:=prefix_rate_grows hv0 hμ hε Q d hQ hQmono hs hquadnum hslack
    (∑i∈range m,c i) hrateSum
  linarith only [hCprefix,hC,hbig]

#print axioms early_terminal_deviation
end
end DotJac20261227.DayThinEarlyDeviation230
