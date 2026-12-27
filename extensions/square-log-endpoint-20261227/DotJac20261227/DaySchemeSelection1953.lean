import Mathlib

open Real Finset
open scoped BigOperators
namespace DotJac20261227.DaySchemeSelection1953
noncomputable section
open Classical

/-- Convert exact reciprocal weight on the original independent cell
box to a cardinal lower bound using the verified width ratio ≤ 2. -/
theorem weight_count {X:Type*} [DecidableEq X] (U B:Finset X) (hBU:B⊆U)
    (a:X→ℝ) {lo σ:ℝ} (hlo:0< lo) (hσ:0≤σ)
    (hweight:∀x∈U,lo ≤  a x ∧ a x ≤ 2*lo)
    (hbad:σ*(∑x∈U,a x)<∑x∈B,a x) :
    σ*(U.card:ℝ)<2*(B.card:ℝ) := by
  have hU : (U.card:ℝ)*lo ≤ ∑x∈U,a x:=by
    have hh:=sum_le_sum (s:=U) (fun x hx=>(hweight x hx).1)
    simpa only [sum_const,nsmul_eq_mul] using hh
  have hB : ∑x∈B,a x ≤ (B.card:ℝ)*(2*lo):=by
    have hh:=sum_le_sum (s:=B) (fun x hx=>(hweight x (hBU hx)).2)
    simpa only [sum_const,nsmul_eq_mul] using hh
  by_contra! hh
  have hmul:=mul_le_mul_of_nonneg_right hh hlo.le
  nlinarith only [mul_le_mul_of_nonneg_left hU hσ,hbad,hB,hmul]

/-- Uniform finite selection of a **qualified** common scheme from the
pointwise actual Lemma231 detection probability. Neither a fixed sample
dimension nor an already-good scheme is assumed. -/
theorem common_qualified_scheme {X Ω :Type*} [DecidableEq X] [DecidableEq Ω]
    (B:Finset X) (S:Finset Ω) (μ:Ω→ℝ) (qual:Ω→Prop) (report:X→Ω→Prop)
    (hμ:∀ω∈S,0≤μ ω) (hm:∑ω∈S,μ ω=1)
    {p:ℝ} (hp:0< p) (hB:0< B.card)
    (hdet:∀x∈B,p ≤ ∑ω∈S.filter (fun ω=>qual ω∧report x ω),μ ω) :
    ∃ω∈S,qual ω ∧ p*(B.card:ℝ)/2≤
      ((B.filter (fun x=>report x ω)).card:ℝ) := by
  let score:=fun ω:Ω=>((B.filter (fun x=>qual ω∧report x ω)).card:ℝ)
  have hscore : ∀ω,score ω=∑x∈B,if qual ω∧report x ω then (1:ℝ) else 0:=by
    intro ω
    dsimp [score]
    rw [←sum_filter]
    simp
  have hdouble : ∑ω∈S,μ ω*score ω=
      ∑x∈B,∑ω∈S.filter (fun ω=>qual ω∧report x ω),μ ω:=by
    calc
      _=∑ω∈S,∑x∈B,if qual ω∧report x ω then μ ω else 0:=by
        apply sum_congr rfl;intro ω _
        rw [hscore,mul_sum]
        apply sum_congr rfl;intro x _
        split_ifs <;> simp
      _=∑x∈B,∑ω∈S,if qual ω∧report x ω then μ ω else 0:=sum_comm
      _=_:=by simp_rw [sum_filter]
  have hbelow : p*(B.card:ℝ)≤∑ω∈S,μ ω*score ω:=by
    rw [hdouble]
    have hh:=sum_le_sum (s:=B) hdet
    simpa only [sum_const,nsmul_eq_mul,mul_comm] using hh
  have hBp:0< p*(B.card:ℝ):=mul_pos hp (by exact_mod_cast hB)
  by_contra! hn
  have hupper : ∀ω∈S,score ω ≤  p*(B.card:ℝ)/2:=by
    intro ω hω
    by_cases hq:qual ω
    · have he:score ω=((B.filter (fun x=>report x ω)).card:ℝ):=by simp [score,hq]
      rw [he]
      exact (hn ω hω hq).le
    · have he:score ω=0:=by simp [score,hq]
      rw [he]
      exact (half_pos hBp).le
  have hsu:∑ω∈S,μ ω*score ω ≤  p*(B.card:ℝ)/2:=by
    calc
      _≤∑ω∈S,μ ω*(p*(B.card:ℝ)/2):=
        sum_le_sum (fun ω hω=>mul_le_mul_of_nonneg_left (hupper ω hω) (hμ ω hω))
      _=_:=by rw [←sum_mul,hm,one_mul]
  linarith only [hbelow,hsu,hBp]

/-- Deterministic averaging after discarding tiny CRT groups: high-degree
points occupy ≥c of the group if the average degree ≥2cN. -/
theorem rich_vertices {Q:Type*} [DecidableEq Q] (S:Finset Q) (degree:Q→ℕ)
    {N c:ℝ} (hN:0< N) (hc:0< c)
    (hdeg:∀x∈S,(degree x:ℝ)≤ N)
    (hmean:2*c*N*(S.card:ℝ)≤∑x∈S,(degree x:ℝ)) :
    c*(S.card:ℝ)≤((S.filter (fun x=>c*N ≤ (degree x:ℝ))).card:ℝ) := by
  let rich:=S.filter (fun x=>c*N ≤ (degree x:ℝ))
  let small:=S.filter (fun x=>¬c*N ≤ (degree x:ℝ))
  have hsplit : ∑x∈S,(degree x:ℝ)=
      ∑x∈rich,(degree x:ℝ)+∑x∈small,(degree x:ℝ):=by
    exact (sum_filter_add_sum_filter_not S (fun x=>c*N ≤ (degree x:ℝ)) (fun x=>(degree x:ℝ))).symm
  have hrich : ∑x∈rich,(degree x:ℝ)≤(rich.card:ℝ)*N:=by
    have hh:=sum_le_sum (s:=rich) (fun x hx=>hdeg x (mem_filter.mp hx).1)
    simpa only [sum_const,nsmul_eq_mul] using hh
  have hsmall : ∑x∈small,(degree x:ℝ)≤(S.card:ℝ)*(c*N):=by
    calc
      _≤∑_x∈small,c*N:=sum_le_sum (fun x hx=>(lt_of_not_ge (mem_filter.mp hx).2).le)
      _=(small.card:ℝ)*(c*N):=by simp
      _≤ _:=mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (filter_subset ..)) (mul_pos hc hN).le
  change c*(S.card:ℝ)≤(rich.card:ℝ)
  by_contra! hh
  have hmul:=mul_lt_mul_of_pos_right hh hN
  nlinarith only [hmean,hsplit,hrich,hsmall,hmul]

#print axioms weight_count
#print axioms common_qualified_scheme
#print axioms rich_vertices
end
end DotJac20261227.DaySchemeSelection1953


