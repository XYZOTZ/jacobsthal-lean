import DotJac20261227.Eq1911InnerGeometry
import DotJac20261227.Eq1911Scale
import DotJac20261227.DayInnerGrid170

/-! The literal second log-grid of §172.3. Keep its ceiling and clipped upper
edge, rather than reusing the outer grid or replacing the cutoff by w^δ. -/
namespace DotJac20261227.Eq1911InnerLabelGrid
open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators Topology
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
open FinitePathMeasures FinitePathGeometry ArrivalKernelGeometry
open Eq1916WordRows Eq1916DiscreteHarmonic Eq1916LabelFlow Eq1911InnerGrid Eq1911InnerGeometry
open DotJac20261227.DayInnerGrid170
noncomputable section
local instance : ∀ p:Prop, Decidable p := Classical.propDecidable

abbrev InnerWord (w δ:ℝ) (n:ℕ):=Fin n→Fin (count w δ)
def loExp (w δ:ℝ) (i:ℕ):ℝ := Real.log (edge w δ i)/Real.log w
def hiExp (w δ:ℝ) (i:ℕ):ℝ := loExp w δ (i+1)
def loWord {w δ:ℝ} {n:ℕ} (u:InnerWord w δ n) (j:Fin n):ℝ := loExp w δ (u j)
def hiWord {w δ:ℝ} {n:ℕ} (u:InnerWord w δ n) (j:Fin n):ℝ := hiExp w δ (u j)

lemma gamma_eq {w:ℝ} (hw:0<w): w^(-10:ℝ)=1/w^10 :=by
  have h : w^(10:ℝ)=w^(10:ℕ):=Real.rpow_natCast w 10
  rw [Real.rpow_neg hw.le,h,one_div]
lemma xi_eq {w:ℝ} (hw:0<w): w^(-20:ℝ)=1/w^20 :=by
  have h : w^(20:ℝ)=w^(20:ℕ):=Real.rpow_natCast w 20
  rw [Real.rpow_neg hw.le,h,one_div]

lemma loWord_formula {w δ:ℝ} (i:ℕ) : loExp w δ i=(lowLog w+(i:ℝ)*step w δ)/Real.log w :=by
  simp [loExp,edge]

/-- Exact finite-cell properties of the actual inner log-grid. -/
structure InnerGridGood (w δ:ℝ) : Prop where
  positive : 0<count w δ
  mono : StrictMono (loExp w δ)
  cell : ∀ i<count w δ,
    (Real.log w)^4≤loExp w δ i ∧ loExp w δ i≤hiExp w δ i ∧
    w^(-20:ℝ)/2 ≤ (hiExp w δ i-loExp w δ i)*Real.log w ∧
    hiExp w δ i-loExp w δ i≤w^(-20:ℝ)/Real.log w ∧ hiExp w δ i≤w^δ

theorem inner_grid_good {δ:ℝ} (hδ:0<δ) : ∀ᶠ w:ℝ in atTop, InnerGridGood w δ :=by
  filter_upwards [inner_grid_eventually hδ,eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ)] with w hg hw hv
  obtain ⟨hn,_,hg⟩:=hg
  have hw0:=zero_lt_one.trans hw
  have hv0:0<Real.log w:=by linarith
  have hd (i:ℕ):Real.log (edge w δ (i+1))-Real.log (edge w δ i)=step w δ:=by
    simp only [edge,Real.log_exp,Nat.cast_add,Nat.cast_one]
    ring
  have hstep : 0<step w δ :=by
    have h := (hg 0 hn).2.1
    rw [hd 0] at h
    exact (show 0<1/(2*w^20) by positivity).trans_le h
  have hmono:StrictMono (loExp w δ):=by
    intro i j hij
    rw [loWord_formula,loWord_formula]
    apply div_lt_div_of_pos_right _ hv0
    nlinarith only [mul_lt_mul_of_pos_right (show (i:ℝ)<j by exact_mod_cast hij) hstep]
  refine ⟨hn,hmono,?_⟩
  intro i hi
  obtain ⟨hpos,hL,hU,hlo⟩:=hg i hi
  have hwidth:(hiExp w δ i-loExp w δ i)*Real.log w=step w δ:=by
    rw [hiExp,loWord_formula,loWord_formula]
    field_simp [hv0.ne']
    push_cast
    ring
  have hend:loExp w δ (count w δ)=w^δ:=by
    rw [loExp,edge_end_inner hw0 hn,upper,Real.log_rpow hw0]
    exact mul_div_cancel_right₀ _ hv0.ne'
  rw [hd] at hL hU
  refine ⟨hlo,(hmono i.lt_succ_self).le,?_,?_,?_⟩
  · rw [hwidth,xi_eq hw0]
    convert hL using 1
    field_simp [hw0.ne']
  · apply (le_div_iff₀ hv0).mpr
    rw [hwidth,xi_eq hw0]
    exact hU
  · rw [hiExp,←hend]
    exact hmono.monotone (Nat.succ_le_of_lt hi)

lemma separated {w δ:ℝ} (hg:InnerGridGood w δ) {i j:ℕ} (hij:i<j) : hiExp w δ i≤loExp w δ j :=
  hg.mono.monotone (Nat.succ_le_of_lt hij)

/-- No additional marked-window constraint: all legal terminal words of the
second actual grid, even if a different stopping policy would mark one. -/
def labels (w δ R K:ℝ) (e:Bool) (n:ℕ):Finset (InnerWord w δ n) :=
  Finset.univ.filter (fun u=> StrictAnti u ∧
    (∀ j<n,bitAt e j=false → 3*pad (loWord u) j-w^(-10:ℝ)/2 ≤
      labelRadius (range j) R (w^(-10:ℝ)) (pad (loWord u))) ∧
    labelRadius (range n) R (w^(-10:ℝ)) (pad (loWord u))≤K)

def innerProducts (w δ R K:ℝ) (e:Bool) (n:ℕ):Finset ℕ :=
  Eq1911InnerGrid.products w (labels w δ R K e n) loWord hiWord

theorem labels_legal {w δ R K:ℝ} (hw:500≤w) (hv:1≤Real.log w) (hg:InnerGridGood w δ)
    {n:ℕ} (hn:n≤⌈100*Real.log w⌉₊) (s:State)
    (hprev:w^δ ≤ currentExponent (Real.log (R+w^(-8:ℝ))) (s,0))
    {u:InnerWord w δ n} (hu:u∈labels w δ R K (bit s) n) :
    LegalBox s (R+w^(-8:ℝ)) ((Real.log w)^4) (K+w^(-8:ℝ)) (loWord u) (hiWord u) :=by
  obtain ⟨hdecr,hkeep,hterm⟩:=(mem_filter.mp hu).2
  have hc (i:Fin n):=hg.cell (u i) (u i).isLt
  apply legal_from_discrete hw hv hn s (loWord u) (hiWord u)
  · exact fun i=>(hc i).1
  · exact fun i=>(hc i).2.1
  · exact fun i=>(hc i).2.2.2.1
  · by_cases h:0<n
    · let i:Fin n:=⟨0,h⟩
      change pad (hiWord u) i.val ≤ _
      rw [pad_coord]
      exact (hc i).2.2.2.2.trans hprev
    · simp [pad,h,(currentExponent_pos _ _).le]
  · intro j hj
    let i:Fin n:=⟨j,by omega⟩
    let k:Fin n:=⟨j+1,hj⟩
    change pad (hiWord u) k.val ≤ pad (loWord u) i.val
    rw [pad_coord,pad_coord]
    exact separated hg (hdecr (by exact j.lt_succ_self : i<k))
  · exact hkeep
  · exact hterm

/-- Exact (1912) short-and-distinct denominator family on the actual second
grid, uniformly for every admissible, possibly increasing, initial ratio. -/
theorem actual_inner_1912 {δ:ℝ} (hδ:0<δ) (hδ1:δ<1) :
    ∀ᶠ w:ℝ in atTop, ∀ R:ℝ,∀ s:State,
      let v:=Real.log w
      let r:=R+w^(-8:ℝ)
      R>v^6 → 9/10*w^δ≤r → w^δ≤currentExponent (Real.log r) (s,0) →
      ((199/100:ℝ)≤ stateRatio s ∨ bit s=false) →
      (∑ n∈range (⌈100*v⌉₊+1),∑ d∈innerProducts w δ R (v^6) (bit s) n,1/(d:ℝ))≤
      (4000*Real.exp 1)*v^15/(w^δ)^2 :=by
  filter_upwards [inner_grid_good hδ,Eq1908OriginalGrid.gap_eventually hδ1,Eq1911InnerGrid.actual_inner_product_sum,
    eventually_ge_atTop (500:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ)] with w hg hgap ht hw hv
  intro R s
  dsimp only
  let v:=Real.log w
  let D:=w^δ
  let r:=R+w^(-8:ℝ)
  let K:=v^6+w^(-8:ℝ)
  let S:=2*v^2
  intro hRK hrD hprev hs
  have hw1:1<w:=by linarith
  have hw0:=zero_lt_one.trans hw1
  have hD:0<D:=Real.rpow_pos_of_pos hw0 _
  have hv0:0<v:=by linarith
  have hr:0<r:=lt_of_lt_of_le (by positivity) hrD
  have hK:K<r:=by dsimp [K,r]; linarith
  have hshift:w^(-8:ℝ)≤1:=Real.rpow_le_one_of_one_le_of_nonpos hw1.le (by norm_num)
  have hv6:1≤v^6:=one_le_pow₀ hv
  have hk2:K≤2*v^6:=by dsimp[K]; linarith
  have hB:K≤S*v^4:=by dsimp[S]; nlinarith only [hk2]
  have hS:1≤S:=by dsimp[S]; nlinarith
  let L (n:ℕ):=labels w δ R (v^6) (bit s) n
  have ha (n:ℕ) (u:InnerWord w δ n) (i:Fin n):=hg.cell (u i) (u i).isLt
  have hvol := ht s r (v^4) K S hr (pow_pos hv0 _) hK hB hS hs L (fun _=>loWord) (fun _=>hiWord)
    (fun n hn u hu=>labels_legal hw hv hg hn s hprev hu)
    (fun n _ u _ i=>⟨(ha n u i).1,(ha n u i).2.1,(ha n u i).2.2.1,
      (mul_le_mul_of_nonneg_right (ha n u i).2.2.2.2 hv0.le).trans (by linarith [Real.rpow_pos_of_pos hw0 (-20:ℝ)])⟩)
    (by intro n _ u _ u' _ hneq
        obtain ⟨j,hj⟩:∃j,u j≠u' j:=by
          by_contra! h
          exact hneq (funext h)
        rcases lt_or_gt_of_ne hj with h|h
        · exact ⟨j,Or.inl (separated hg h)⟩
        · exact ⟨j,Or.inr (separated hg h)⟩)
  change _ ≤ (4000*Real.exp 1)*v^15/D^2
  apply hvol.trans
  have hE:Real.exp (101/w)≤Real.exp 1:=Real.exp_le_exp.mpr ((div_le_iff₀ hw0).mpr (by linarith))
  have hb:0≤(4*(⌈100*v⌉₊:ℝ)+1)*(K/r)^2*S:=by dsimp [S]; positivity
  calc
    _ ≤ Real.exp 1*((4*(⌈100*v⌉₊:ℝ)+1)*(K/r)^2*S) := mul_le_mul_of_nonneg_right hE hb
    _ ≤ Real.exp 1*(4000*v^15/D^2) := mul_le_mul_of_nonneg_left
      (Eq1911Scale.inner_1912_weight_scale hv hD hrD (by dsimp[K]; positivity) hk2) (Real.exp_pos _).le
    _ = _ := by ring

end
end DotJac20261227.Eq1911InnerLabelGrid
