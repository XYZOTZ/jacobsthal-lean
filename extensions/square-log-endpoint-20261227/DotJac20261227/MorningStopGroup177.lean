import DotJac20261227.StopActualSubsegment177
import DotJac20261227.StopUpperOriginal177
import DotJac20261227.StopGroupMargin177

open Finset Filter
open scoped BigOperators Topology Classical
namespace DotJac20261227.MorningStopGroup177
open StopActualSubsegment177 StopUpperOriginal177 StopGroupMargin177
open StopLiftClasses177 StopJointLower177 PrimeNearFull177 OddPrimeProduct177
noncomputable section

/-- The actual prime interval, including its exactly half-open endpoint convention. -/
theorem mem_primePopulation_iff {X h : ℝ} {p : ℕ} (hX : 0 ≤ X) :
    p ∈ primePopulation X h ↔ p.Prime ∧ X-h < (p:ℝ) ∧ (p:ℝ) ≤ X := by
  simp only [primePopulation, mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hX]
  tauto

/-- The disjoint union formula for *literal* prime samples. Works for a nonlinear
weight f as well, since no independence, density or common average is used. -/
theorem sum_pop_split (x y z : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (f : ℕ → ℝ) :
    (∑ p ∈ primePopulation z (z-x), f p) =
      (∑ p ∈ primePopulation y (y-x), f p) + ∑ p ∈ primePopulation z (z-y), f p := by
  have hy := hx.trans hxy
  have hz := hy.trans hyz
  have hd : Disjoint (primePopulation y (y-x)) (primePopulation z (z-y)) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp1 hp2
    obtain ⟨_,_,hu⟩ := (mem_primePopulation_iff hy).mp hp1
    obtain ⟨_,hl,_⟩ := (mem_primePopulation_iff hz).mp hp2
    linarith
  have he : primePopulation z (z-x) =
      primePopulation y (y-x) ∪ primePopulation z (z-y) := by
    ext p
    simp only [Finset.mem_union, mem_primePopulation_iff hy, mem_primePopulation_iff hz]
    constructor
    · rintro ⟨hP,hl,hu⟩
      by_cases hp : (p:ℝ) ≤ y
      · exact Or.inl ⟨hP, by linarith, hp⟩
      · exact Or.inr ⟨hP, by linarith, hu⟩
    · rintro (⟨hP,h1,h2⟩|⟨hP,h1,h2⟩) <;> exact ⟨hP,by linarith,by linarith⟩
  rw [he, sum_union hd]

def endpoint (x h : ℝ) (k : ℕ) : ℝ := x+(k:ℝ)*h
@[simp] theorem endpoint_zero (x h : ℝ) : endpoint x h 0=x := by simp [endpoint]
@[simp] theorem endpoint_succ (x h : ℝ) (i : ℕ) :
    endpoint x h (i+1)=endpoint x h i+h := by simp [endpoint,Nat.cast_add]; ring

theorem start_le_endpoint {x h : ℝ} (hh : 0 ≤ h) (i : ℕ) : x ≤ endpoint x h i := by
  unfold endpoint
  linarith [mul_nonneg (Nat.cast_nonneg i (α:=ℝ)) hh]

theorem endpoint_le {x h : ℝ} (hh : 0 ≤ h) {i k : ℕ} (hi : i ≤ k) :
    endpoint x h i ≤ endpoint x h k := by
  unfold endpoint
  gcongr

/-- Addition of uniform *relative* estimates incurs no loss depending on the
number of cells, even if that number tends to infinity. Each actual prime
is counted exactly once. -/
theorem sum_actual_mesh (x h : ℝ) (hx : 0≤x) (hh : 0≤h) (k : ℕ) (f : ℕ→ℝ) :
    (∑ p ∈ primePopulation (endpoint x h k) (endpoint x h k-x), f p) =
    ∑ i ∈ range k, ∑ p ∈ primePopulation (endpoint x h (i+1)) h, f p := by
  induction k with
  | zero =>
    have empty : primePopulation x 0 = ∅ := by
      ext p
      simp [mem_primePopulation_iff hx]
    simp [empty]
  | succ k ih =>
    let y := endpoint x h k
    let z := endpoint x h (k+1)
    have hy : x≤y := start_le_endpoint hh k
    have hz : y≤z := endpoint_le hh (Nat.le_succ _)
    have hzy : z-y=h := by dsimp [z,y]; rw [endpoint_succ]; ring
    rw [Finset.sum_range_succ, ←ih]
    simpa only [hzy] using sum_pop_split x y z hx hy hz f

/-- Variables describing the whole actual p-segment; no per-cell prime or
sieve assumptions. All explicit scale tests are performed at the two endpoints. -/
theorem uniform_mesh_stop_group {α₂ α₃ C : ℝ}
    (hα₂ : 0≤α₂) (hα : α₂<α₃) (hC : 0<C) :
    ∃ P₀ : ℝ, 2 ≤ P₀ ∧ ∀ᶠ w : ℝ in atTop,
      ∀ (P Q Y q' : ℕ) (A : ℤ) (a : ℕ→ℤ) (x h : ℝ) (k : ℕ) (G : Finset ℕ),
      let b := endpoint x h k
      let B := primePopulation b (b-x)
      let J := fun p : ℕ ↦ (Y:ℝ)/((p:ℝ)*(q':ℝ))
      let T := fun p : ℕ ↦ (actualT Q Y P p q' A a).card
      P₀≤(P:ℝ) → P.Prime → 0<Q → Q<P → 0<q' → A.natAbs.Coprime Q →
      (∀ t∈q'.primeFactors, P≤t) → 2000≤Y →
      0<h → (P:ℝ)≤x → b≤(101/100:ℝ)*x →
      (P:ℝ)^2≤(Y:ℝ)/(b*(q':ℝ)) →
      (Y:ℝ)/(x*(q':ℝ))≤(P:ℝ)^(218/100:ℝ) →
      (Q:ℝ)+|(A:ℝ)|/(Y:ℝ)≤(P:ℝ)^((1:ℝ)/200) →
      ((Q:ℝ)+|(A:ℝ)|/(Y:ℝ))*(h/x)≤(Q:ℝ)/4000 →
      8000<(P:ℝ)^((1:ℝ)/200) →
      Real.log w*w^α₃ ≤ Real.log x → Real.log b≤2*w →
      Real.log (P:ℝ)≤Real.log w*w^(α₂+(α₃-α₂)/4) →
      Real.log ((Q*radical Q:ℕ):ℝ)+Real.log (b/h)≤C*Real.log w*w^(α₂+(α₃-α₂)/4) →
      Real.log b≤(1+1/1000:ℝ)*Real.log x →
      G⊆B → ((B\G).card:ℝ)≤(6/100:ℝ)*(B.card:ℝ) →
      (42/100:ℝ)*primeBase P*(∑ p∈B,J p) ≤ ∑ p∈B,(T p:ℝ) ∧
      (∀ p∈B,(T p:ℝ)≤2*primeBase P*J p) ∧
      (2988/10000:ℝ)*primeBase P*(∑ p∈B,J p) ≤ ∑ p∈G,(T p:ℝ) := by
  obtain ⟨P₁,hP₁,hsub⟩ := uniform_actual_subsegment hα₂ hα hC
  obtain ⟨P₂,hupper⟩ := uniform_original_actualT_upper
  refine ⟨max P₁ P₂,hP₁.trans (le_max_left _ _),?_⟩
  filter_upwards [hsub] with w hsubw
  intro P Q Y q' A a x h k G
  dsimp only
  let b := endpoint x h k
  let B := primePopulation b (b-x)
  let J := fun p : ℕ ↦ (Y:ℝ)/((p:ℝ)*(q':ℝ))
  let T := fun p : ℕ ↦ (actualT Q Y P p q' A a).card
  intro hP hp hQ hQP hq hA hmin hY hh hx hnear hJlo hJhi hCoeff hThin hlarge hXlo hXhi hPlog hCost hLog hG hbad
  have hp₁ : P₁≤(P:ℝ) := (le_max_left _ _).trans hP
  have hp₂ : P₂≤(P:ℝ) := (le_max_right _ _).trans hP
  have hP1 : (1:ℝ)≤P := by linarith
  have hPpos : (0:ℝ)<P := by linarith
  have hxpos : 0<x := by linarith
  have hb : x≤b := start_le_endpoint hh.le k
  have hQ' : (1:ℝ)≤Q := by exact_mod_cast hQ
  have hY' : (0:ℝ)<Y := by exact_mod_cast (by omega : 0<Y)
  have hq' : (0:ℝ)<q' := by exact_mod_cast hq
  let coeff : ℝ := (Q:ℝ)+|(A:ℝ)|/(Y:ℝ)
  have hcpos : 0≤coeff := by dsimp [coeff]; positivity
  let j := fun u : ℝ ↦ (Y:ℝ)/(u*(q':ℝ))
  have hjmono {u v : ℝ} (hu : 0<u) (huv : u≤v) : j v≤j u := by
    dsimp [j]
    apply div_le_div_of_nonneg_left hY'.le (mul_pos hu hq')
    exact mul_le_mul_of_nonneg_right huv hq'.le
  have htarget {u : ℝ} : ((Q:ℝ)*(Y:ℝ)+|(A:ℝ)|)/(u*(q':ℝ))=coeff*j u := by
    dsimp [coeff,j]
    rw [← mul_div_assoc,add_mul,div_mul_cancel₀ _ hY'.ne']
  have hsub_i (i : ℕ) (hi : i∈range k) :
      (42/100:ℝ)*primeBase P*(∑ p∈primePopulation (endpoint x h (i+1)) h, J p) ≤
        ∑ p∈primePopulation (endpoint x h (i+1)) h,(T p:ℝ) := by
    let u := endpoint x h i
    let v := endpoint x h (i+1)
    have hux : x≤u := start_le_endpoint hh.le i
    have huv : u≤v := endpoint_le hh.le (Nat.le_succ i)
    have hvb : v≤b := endpoint_le hh.le (mem_range.mp hi)
    have hu : 0<u := hxpos.trans_le hux
    have hv : 0<v := hu.trans_le huv
    have hvh : v-h=u := by dsimp [v,u]; rw [endpoint_succ]; ring
    have hwidth : h/v≤h/x := div_le_div_of_nonneg_left hh.le hxpos (hux.trans huv)
    have hjpos : 0≤j u := by dsimp [j]; positivity
    have hjlo : (P:ℝ)^2≤j u := hJlo.trans (hjmono hu (huv.trans hvb))
    have hjhi : j u≤(P:ℝ)^(218/100:ℝ) := (hjmono hxpos hux).trans hJhi
    have hheight : coeff*j u≤(P:ℝ)^(222/100:ℝ) := calc
      _ ≤ (P:ℝ)^((1:ℝ)/200)*(P:ℝ)^(218/100:ℝ) := mul_le_mul hCoeff hjhi hjpos (Real.rpow_nonneg hPpos.le _)
      _ = (P:ℝ)^((1:ℝ)/200+218/100) := (Real.rpow_add hPpos _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
    have hbound : coeff*j u≤(Q:ℝ)*j u*(P:ℝ)^((1:ℝ)/200) := calc
      _ ≤ (P:ℝ)^((1:ℝ)/200)*j u := mul_le_mul_of_nonneg_right hCoeff hjpos
      _ ≤ _ := by
        rw [mul_comm ((P:ℝ)^((1:ℝ)/200)), mul_assoc, mul_comm (j u), ←mul_assoc,
          mul_comm (Q:ℝ),mul_assoc]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hQ') (mul_nonneg hjpos (Real.rpow_nonneg hPpos.le ((1:ℝ)/200)))]
    have hthin' : coeff*j u*(h/v)≤(Q:ℝ)*j u/4000 := calc
      _ = coeff*(h/v)*j u := by ring
      _ ≤ ((Q:ℝ)/4000)*j u := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hwidth hcpos).trans hThin) hjpos
      _ = _ := by ring
    apply hsubw P Q Y q' A a v h (222/100) hp₁ hp hQ hQP hq hA hmin hY hh (by linarith)
    · simpa only [hvh] using hx.trans hux
    · norm_num
    · rfl
    · simpa only [hvh] using hjlo
    · simpa only [hvh,htarget] using hheight
    · simpa only [hvh,htarget] using hbound
    · simpa only [hvh,htarget] using hthin'
    · exact hlarge
    · exact hXlo.trans (Real.log_le_log hxpos (hux.trans huv))
    · exact (Real.log_le_log hv hvb).trans hXhi
    · exact hPlog
    · apply le_trans _ hCost
      gcongr
    · rw [hvh]
      exact ((Real.log_le_log hv hvb).trans hLog).trans (mul_le_mul_of_nonneg_left (Real.log_le_log hxpos hux) (by norm_num))
  have lower : (42/100:ℝ)*primeBase P*(∑ p∈B,J p) ≤ ∑ p∈B,(T p:ℝ) := by
    dsimp only [B,b]
    rw [sum_actual_mesh _ _ hxpos.le hh.le _ J,sum_actual_mesh _ _ hxpos.le hh.le _ (fun p ↦ (T p:ℝ)),mul_sum]
    exact sum_le_sum hsub_i
  have memB {p : ℕ} (hpB : p∈B) : p.Prime ∧ x<(p:ℝ) ∧ (p:ℝ)≤b := by
    simpa only [sub_sub_cancel] using (mem_primePopulation_iff (hxpos.le.trans hb)).mp hpB
  have upper : ∀ p∈B, (T p:ℝ) ≤ 2*primeBase P*J p := by
    intro p hpB
    obtain ⟨hp',hpx,hpb⟩ := memB hpB
    have hl : (P:ℝ)^2≤j (p:ℝ) := hJlo.trans (hjmono (hxpos.trans hpx) hpb)
    have hJnat : (P:ℝ)^2≤(Y:ℝ)/((p*q':ℕ):ℝ) := by simpa [j] using hl
    have ht := hupper P Q Y p q' hp₂ hQ hQP hp' (by exact_mod_cast hx.trans hpx.le) hq hmin hJnat A a
    simpa [T,J,Nat.cast_mul,mul_comm,mul_left_comm,mul_assoc] using ht
  refine ⟨lower,upper,?_⟩
  have hmassratio : j x≤(101/100:ℝ)*j b := by
    dsimp [j]
    have hbpos := hxpos.trans_le hb
    change b≤(101/100:ℝ)*x at hnear
    field_simp; nlinarith only [hnear]
  exact stopping_group_margin B G hG J T (primeBase P) (j b) (j x) (primeBase_pos P).le
    (fun p hp ↦ hjmono (hxpos.trans (memB hp).2.1) (memB hp).2.2)
    (fun p hp ↦ hjmono hxpos (memB hp).2.1.le)
    (div_nonneg hY'.le (mul_nonneg (hxpos.le.trans hb) hq'.le)) hmassratio hbad lower upper

#print axioms sum_pop_split
#print axioms sum_actual_mesh
#print axioms uniform_mesh_stop_group
end
end DotJac20261227.MorningStopGroup177


