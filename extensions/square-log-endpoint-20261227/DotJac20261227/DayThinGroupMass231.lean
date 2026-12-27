import DotJac20261227.DayThinRates230
import DotJac20261227.Eq1908SelectedCells

open Real Filter Finset
open scoped Topology BigOperators
namespace DotJac20261227.DayThinGroupMass231
open OAI.Erdos970 ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
open DotJac20261227.DayThinRates230
noncomputable section
open Classical

def primeGroup (w δ:ℝ) (z:ℤ) : Finset ℕ :=
  (testP w δ).filter (fun p=>⌊log (x w p)⌋=z)

/-- Lemma 231's moving groups have uniform reciprocal mean  ≤ 1.1.
The lowest group is clipped at .8 to keep the exact PNT range a ≥ .5;
upper endpoints retain their literal half-open convention. -/
theorem actual_group_mean {δ:ℝ} (hδ:0 < δ) :
    ∀ᶠ w:ℝ in atTop,∀z:ℤ,∑p∈primeGroup w δ z,1/(p:ℝ) ≤ 11/10 := by
  obtain ⟨c,C,W,hc,hC,hW,hPNT⟩:=harmonic_prime_measure
  have hlim : Tendsto (fun v:ℝ=>C*exp (-c*sqrt ((4/5:ℝ)*v))) atTop (𝓝 0):=by
    have h1:Tendsto (fun v:ℝ=>(4/5:ℝ)*v) atTop atTop:=
      tendsto_id.const_mul_atTop (by norm_num)
    have h2:=tendsto_sqrt_atTop.comp h1
    have h3:=tendsto_neg_atTop_atBot.comp (h2.const_mul_atTop hc)
    simpa only [Function.comp_apply,zero_mul,mul_zero,←neg_mul] using ((tendsto_exp_atBot.comp h3).const_mul C)
  filter_upwards [actual_x_bounds hδ,eventually_ge_atTop W,eventually_gt_atTop (1:ℝ),
    (hlim.comp tendsto_log_atTop).eventually_lt_const (show (0:ℝ) < 1/10 by norm_num)] with w hx hwW hw hsmall
  intro z
  let G:=primeGroup w δ z
  let a:=max (4/5:ℝ) (exp (z:ℝ))
  let b:=exp ((z:ℝ)+1)
  have hv:=log_pos hw
  have hw0:=zero_lt_one.trans hw
  have ha0:0 < a:=lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hb0:0 < b:=exp_pos _
  by_cases hG:G.Nonempty
  · have hInterval (p:ℕ) (hp:p∈G):p.Prime ∧ a ≤ x w p ∧ x w p < b:=by
      obtain ⟨hpP,hz⟩:=mem_filter.mp hp
      obtain ⟨hpr,hxlo,hxhi⟩:=hx p hpP
      have hx0:0 < x w p:=lt_of_lt_of_le (by norm_num) hxlo
      have hL:(z:ℝ) ≤ log (x w p):=by rw [←hz];exact Int.floor_le _
      have hU:log (x w p) < (z:ℝ)+1:=by rw [←hz];exact Int.lt_floor_add_one _
      have ha:x w p ≥ a:=max_le (by linarith only [hxlo])
        ((exp_le_exp.mpr hL).trans_eq (exp_log hx0))
      have hb:x w p < b:=(exp_log hx0).symm.trans_lt (exp_lt_exp.mpr hU)
      exact ⟨hpr,ha,hb⟩
    obtain ⟨p,hp⟩:=hG
    have hab:a ≤ b:=(hInterval p hp).2.1.trans (hInterval p hp).2.2.le
    let B:= (Nat.primesLE ⌊w^b⌋₊).filter (fun p=>intervalGuard true false a b (primeExponent w p))
    have hsub:G ⊆ B:=by
      intro p hp
      obtain ⟨hpr,hal,hbu⟩:=hInterval p hp
      have hp0:0 < (p:ℝ):=by exact_mod_cast hpr.pos
      have hlogp:log (p:ℝ) ≤ b*log w:=(div_le_iff₀ hv).mp hbu.le
      have hpow:(p:ℝ) ≤ w^b:=by
        rw [rpow_def_of_pos hw0,←exp_log hp0]
        exact exp_le_exp.mpr (by linarith only [hlogp])
      refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff' hpr.ne_zero).mpr hpow,hpr⟩,?_⟩
      change a ≤ x w p  ∧  x w p < b
      exact ⟨hal,hbu⟩
    have hmass : (∑p∈B,1/(p:ℝ))=harmonicMass w true false a b:=by
      unfold B harmonicMass
      simp only [Finset.sum_filter,one_div]
    have hlogA:(z:ℝ) ≤ log a:=by
      have hh:=log_le_log (exp_pos _) (le_max_right (4/5:ℝ) (exp (z:ℝ)))
      simpa only [log_exp] using hh
    have hlogB:log b=(z:ℝ)+1:=log_exp _
    have hErr:C*exp (-c*sqrt (a*log w)) ≤ 1/10:=by
      have hs:sqrt ((4/5:ℝ)*log w) ≤ sqrt (a*log w):=
        sqrt_le_sqrt (mul_le_mul_of_nonneg_right (le_max_left _ _) hv.le)
      have hExp:exp (-c*sqrt (a*log w)) ≤ exp (-c*sqrt ((4/5:ℝ)*log w)):=
        exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs (by linarith))
      exact (mul_le_mul_of_nonneg_left hExp hC.le).trans hsmall.le
    have hP:=(abs_le.mp (hPNT w hwW a b ((by norm_num : (1/2:ℝ) ≤ 4/5).trans (le_max_left _ _)) hab true false)).2
    calc
      _ ≤ ∑p∈B,1/(p:ℝ):=sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
      _=harmonicMass w true false a b:=hmass
      _ ≤ _:=by linarith only [hP,hlogA,hlogB,hErr]
  · have hEmpty:G=∅:=not_nonempty_iff_eq_empty.mp hG
    change (∑p∈G,1/(p:ℝ)) ≤ _
    rw [hEmpty,sum_empty]
    norm_num

#print axioms actual_group_mean
end
end DotJac20261227.DayThinGroupMass231
