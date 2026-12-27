import DotJac20261227.FixedHalfPlaneEq1963

open scoped BigOperators Topology
open Filter

namespace OAI.Erdos970.Erdos970Dependency.SiegelWalfisz

/-- The actual finite prime log-weight on the original open-left, closed-right
interval. Endpoints are real; prime comparisons use their real casts. -/
noncomputable def primeIntervalLogWeight {q : ℕ} (a : ZMod q) (X h : ℝ) : ℝ :=
  ∑ n ∈ (Finset.range (⌊X⌋₊+1)).filter
    (fun n : ℕ => X-h < (n:ℝ) ∧ n.Prime ∧ (n:ZMod q)=a), Real.log n

theorem fixedPlane_theta_interval_identity {q : ℕ} (a : ZMod q) (X h : ℝ)
    (hh : 0≤h) (hhX : h≤X) :
    residueTheta a X-residueTheta a (X-h)=primeIntervalLogWeight a X h := by
  classical
  let S := Finset.range (⌊X⌋₊+1)
  let U := Finset.range (⌊X-h⌋₊+1)
  have hle : X-h≤X := by linarith
  have hnon : 0≤X-h := by linarith
  have hfloor : ⌊X-h⌋₊≤⌊X⌋₊ := Nat.floor_mono hle
  have hsub : U ⊆ S := by
    intro n hn
    simp only [U,S,Finset.mem_range] at hn ⊢
    omega
  have hfilter : S.filter (fun n => n∈U)=U := by
    ext n
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp (fun hn => hsub hn)
  have hsum : ∑ n ∈ U, residuePrimeWeight a n =
      ∑ n ∈ S, if n∈U then residuePrimeWeight a n else 0 := by
    rw [←Finset.sum_filter,hfilter]
  unfold residueTheta primeIntervalLogWeight
  change (∑ n ∈ S, residuePrimeWeight a n) -
    (∑ n ∈ U, residuePrimeWeight a n) =
    ∑ n ∈ S.filter (fun n : ℕ => X-h < (n:ℝ) ∧ n.Prime ∧ (n:ZMod q)=a), Real.log n
  rw [hsum,←Finset.sum_sub_distrib,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  have hU : n∉U ↔ X-h<(n:ℝ) := by
    simp only [U,Finset.mem_range,not_lt]
    change ⌊X-h⌋₊+1 ≤ n ↔ _
    rw [←Nat.floor_lt hnon]
    omega
  rw [residuePrimeWeight_eq]
  by_cases hu : n∈U
  · have hnot : ¬X-h<(n:ℝ) := fun h => (hU.mpr h) hu
    simp [hu,hnot]
  · have hh' := hU.mp hu
    simp [hu,hh']

theorem fixedPlane_eq1963_actual_sum {a2 a3 C A : ℝ}
    (ha : a2<a3) (ha3 : 0<a3) (hC : 0<C) (hA : 0<A) :
    ∀ᶠ w : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a →
      ∀ X h : ℝ, 1≤X → 0<h → h≤X →
      Real.log w*w^a3≤Real.log X → Real.log X≤2*w →
      Real.log ((q:ℝ)*X/h)≤C*Real.log w*w^a2 →
      |primeIntervalLogWeight a X h/(h/(q.totient:ℝ))-1|≤w^(-A) := by
  filter_upwards [fixedPlane_eq1963_scale ha ha3 hC hA] with w hw
  intro q _ a ha X h hX hh hhX hl hh' hL
  rw [←fixedPlane_theta_interval_identity a X h hh.le hhX]
  exact hw q a ha X h hX hh hhX hl hh' hL

end OAI.Erdos970.Erdos970Dependency.SiegelWalfisz
