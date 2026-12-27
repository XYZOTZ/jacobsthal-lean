import DotJac20261227.PrimeNearFull177

namespace DotJac20261227.StopGeometry177
open Finset Filter
open scoped BigOperators Topology Classical
open PrimeNearFull177
noncomputable section

/-- Shrink both endpoints by e=η(R−L), delete the central |m|<e,
then discard any sign component shorter than e. The endpoint shrink
keeps even the reflected negative interval strictly inside the
original common intersection, independent of open/closed conventions. -/
def posLo (L _R e : ℝ) : ℝ := max (L+e) e
def posHi (_L R e : ℝ) : ℝ := R-e
def negLo (_L R e : ℝ) : ℝ := max (-(R-e)) e
def negHi (L _R e : ℝ) : ℝ := -(L+e)
def keptLength (lo hi e : ℝ) : ℝ := if e≤hi-lo then hi-lo else 0

def componentPrimes (lo hi e : ℝ) (d : ℕ) : Finset ℕ :=
  if e≤hi-lo then primePopulation (hi/(d:ℝ)) ((hi-lo)/(d:ℝ)) else ∅

def posPrimes (L R e : ℝ) (d : ℕ) : Finset ℕ :=
  componentPrimes (posLo L R e) (posHi L R e) e d
def negPrimes (L R e : ℝ) (d : ℕ) : Finset ℕ :=
  componentPrimes (negLo L R e) (negHi L R e) e d

theorem raw_sign_lengths (l r e : ℝ) (_hlr : l≤r) (he : 0≤e) :
    r-l-2*e ≤ max 0 (r-max l e) + max 0 (-l-max (-r) e) := by
  by_cases hL : l≤e
  · rw [max_eq_right hL]
    by_cases hR : -r≤e
    · rw [max_eq_right hR]
      linarith [le_max_right (0:ℝ) (r-e),le_max_right (0:ℝ) (-l-e)]
    · rw [max_eq_left (le_of_not_ge hR)]
      linarith [le_max_left (0:ℝ) (r-e),le_max_right (0:ℝ) (-l- -r)]
  · rw [max_eq_left (le_of_not_ge hL)]
    linarith [le_max_right (0:ℝ) (r-l),le_max_left (0:ℝ) (-l-max (-r) e)]

theorem keptLength_lower (lo hi e : ℝ) (he : 0≤e) :
    max 0 (hi-lo)-e≤keptLength lo hi e := by
  unfold keptLength
  by_cases h : e≤hi-lo
  · rw [ite_eq_left h,max_eq_right (he.trans h)]
    linarith
  · rw [ite_eq_right h]
    have hm : max 0 (hi-lo)≤e := max_le he (le_of_not_ge h)
    linarith

theorem keptLength_nonneg (lo hi e : ℝ) (he : 0≤e) : 0≤keptLength lo hi e := by
  unfold keptLength
  split <;> linarith

/-- Actual retained sign lengths lose at most 6e: two from endpoint
shrink, two central, and at most one e from each discarded sign part. -/
theorem retained_total (L R e : ℝ) (he : 0≤e) (hI : 2*e≤R-L) :
    R-L-6*e≤keptLength (posLo L R e) (posHi L R e) e+
      keptLength (negLo L R e) (negHi L R e) e := by
  have hraw := raw_sign_lengths (L+e) (R-e) e (by linarith) he
  have hp := keptLength_lower (posLo L R e) (posHi L R e) e he
  have hn := keptLength_lower (negLo L R e) (negHi L R e) e he
  simp only [posLo,posHi,negLo,negHi] at hp hn ⊢
  linarith only [hraw,hp,hn]

/-- True divided component geometry: after choosing d, the actual length
is at least X^(63/64), not the manuscript's older P^-.05 ratio.
The concrete P^-1/100 scale follows from the original P^-o(1). -/
theorem divided_geometry (P B lo hi e : ℝ) (d : ℕ) (hP : 1<P)
    (hd : 0<d) (he : 0<e) (hlo : e≤lo) (hhi : hi≤B)
    (hkeep : e≤hi-lo) (hcut : P<e/(d:ℝ))
    (hB : 0<B) (hratio : P^(-(1/100):ℝ)≤e/B) :
    P<hi/(d:ℝ) ∧ 0<(hi-lo)/(d:ℝ) ∧
      (hi-lo)/(d:ℝ)≤hi/(d:ℝ) ∧
      (hi/(d:ℝ))^(63/64:ℝ)≤(hi-lo)/(d:ℝ) := by
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  have hp0 : 0<P := by linarith
  have hlo0 : 0≤lo := he.le.trans hlo
  have hhi0 : 0<hi := by linarith
  let X := hi/(d:ℝ)
  let h := (hi-lo)/(d:ℝ)
  have hXP : P<X := hcut.trans_le (div_le_div_of_nonneg_right (by linarith) hd0.le)
  have hX : 0<X := hp0.trans hXP
  have hh : 0<h := div_pos (by linarith) hd0
  have hhX : h≤X := div_le_div_of_nonneg_right (by linarith) hd0.le
  have heB : e/B≤(hi-lo)/hi := by
    calc
      _ ≤ (hi-lo)/B := div_le_div_of_nonneg_right hkeep hB.le
      _ ≤ _ := div_le_div_of_nonneg_left (by linarith) hhi0 hhi
  have hrat : X^(-(1/64):ℝ)≤h/X := by
    calc
      _ ≤ P^(-(1/64):ℝ) := Real.rpow_le_rpow_of_nonpos hp0 hXP.le (by norm_num)
      _ ≤ P^(-(1/100):ℝ) := Real.rpow_le_rpow_of_exponent_le hP.le (by norm_num)
      _ ≤ e/B := hratio
      _ ≤ (hi-lo)/hi := heB
      _ = h/X := by dsimp [X,h]; field_simp [hd0.ne',hhi0.ne']
  refine ⟨hXP,hh,hhX,?_⟩
  have hmul := (le_div_iff₀ hX).mp hrat
  have heq : X^(-(1/64):ℝ)*X=X^(63/64:ℝ) := by
    calc
      _ = X^(-(1/64):ℝ)*X^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hX]; congr 1; norm_num
  exact heq ▸ hmul

/-- Every actual retained prime is above P and maps to a positive m
in the original OPEN common interval. -/
theorem pos_prime_sound {L R e P : ℝ} {d p : ℕ}
    (hd : 0<d) (he : 0<e) (hcut : P<e/(d:ℝ))
    (hp : p∈posPrimes L R e d) :
    p.Prime ∧ P<(p:ℝ) ∧ L<(d*p:ℕ) ∧ ((d*p:ℕ):ℝ)<R := by
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  unfold posPrimes componentPrimes at hp
  split_ifs at hp with hkeep
  · obtain ⟨hmem,hlo,hprime⟩ := mem_filter.mp hp
    have hhi0 : 0<posHi L R e := by
      have h : e≤posLo L R e := le_max_right _ _
      linarith
    have htop : (p:ℝ)≤posHi L R e/(d:ℝ) := by
      have hh := mem_range.mp hmem
      exact (Nat.cast_le.mpr (by omega : p≤⌊posHi L R e/(d:ℝ)⌋₊)).trans
        (Nat.floor_le (by positivity))
    have hlo' : posLo L R e/(d:ℝ)<p := by
      convert hlo using 1
      ring
    have hprodlo := (div_lt_iff₀ hd0).mp hlo'
    have hprodhi := (le_div_iff₀ hd0).mp htop
    refine ⟨hprime,hcut.trans_le ?_,?_,?_⟩
    · exact (div_le_div_of_nonneg_right (le_max_right _ _) hd0.le).trans hlo'.le
    · push_cast
      unfold posLo at hprodlo
      linarith [le_max_left (L+e) e]
    · push_cast
      unfold posHi at hprodhi
      linarith
  · simp at hp

/-- Negative reflected component: all images −d·p lie strictly
inside I, so the half-open interval orientation cannot lose endpoints. -/
theorem neg_prime_sound {L R e P : ℝ} {d p : ℕ}
    (hd : 0<d) (he : 0<e) (hcut : P<e/(d:ℝ))
    (hp : p∈negPrimes L R e d) :
    p.Prime ∧ P<(p:ℝ) ∧ L< -((d*p:ℕ):ℝ) ∧ -((d*p:ℕ):ℝ)<R := by
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  unfold negPrimes componentPrimes at hp
  split_ifs at hp with hkeep
  · obtain ⟨hmem,hlo,hprime⟩ := mem_filter.mp hp
    have hhi0 : 0<negHi L R e := by
      have h := le_max_right (-(R-e)) e
      unfold negLo at hkeep
      linarith
    have htop : (p:ℝ)≤negHi L R e/(d:ℝ) := by
      have hh := mem_range.mp hmem
      exact (Nat.cast_le.mpr (by omega : p≤⌊negHi L R e/(d:ℝ)⌋₊)).trans
        (Nat.floor_le (by positivity))
    have hlo' : negLo L R e/(d:ℝ)<p := by
      convert hlo using 1
      ring
    have hprodlo := (div_lt_iff₀ hd0).mp hlo'
    have hprodhi := (le_div_iff₀ hd0).mp htop
    refine ⟨hprime,hcut.trans_le ?_,?_,?_⟩
    · exact (div_le_div_of_nonneg_right (le_max_right _ _) hd0.le).trans hlo'.le
    · push_cast
      unfold negHi at hprodhi
      linarith
    · push_cast
      unfold negLo at hprodlo
      linarith [le_max_left (-(R-e)) e]
  · simp at hp

/-- Real-endpoint component count, given the accepted generic near-full
prime theorem at X and exact stopping scale h/X. -/
theorem component_lower {δ P B s lo hi e : ℝ} {d : ℕ}
    (_hδ : 0≤δ) (hδ1 : δ≤1) (hP : 1<P) (hs : 0<s) (hd : 0<d)
    (he : 0<e) (hlo : e≤lo) (hhi : hi≤B) (hcut : P<e/(d:ℝ))
    (hB : 0<B) (hBP : B≤P^s) (hratio : P^(-(1/100):ℝ)≤e/B)
    (hprime : ∀ X : ℝ, P<X → ∀ h : ℝ, 0<h → h≤X → X^(63/64:ℝ)≤h →
      (1-δ)*h/Real.log X≤((primePopulation X h).card:ℝ)) :
    (1-δ)*keptLength lo hi e/((d:ℝ)*s*Real.log P)≤
      ((componentPrimes lo hi e d).card:ℝ) := by
  unfold keptLength componentPrimes
  by_cases hkeep : e≤hi-lo
  · simp only [hkeep,ite_true]
    obtain ⟨hXP,hh,hhX,hnear⟩ := divided_geometry P B lo hi e d hP hd he hlo hhi hkeep hcut hB hratio
    have hd1 : (1:ℝ)≤d := by exact_mod_cast hd
    have hXpos : 0<hi/(d:ℝ) := by linarith
    have hXhi : hi/(d:ℝ)≤hi := div_le_self (by linarith) hd1
    have hlog : Real.log (hi/(d:ℝ)) ≤ s*Real.log P := by
      have h := Real.log_le_log hXpos (hXhi.trans (hhi.trans hBP))
      simpa only [Real.log_rpow (by linarith : 0<P),mul_comm (Real.log P) s] using h
    have hlogpos : 0<Real.log (hi/(d:ℝ)) := Real.log_pos (by linarith)
    calc
      _ = ((1-δ)*((hi-lo)/(d:ℝ)))/(s*Real.log P) := by field_simp [show (d:ℝ)≠0 by positivity,hs.ne',(Real.log_pos hP).ne']
      _ ≤ ((1-δ)*((hi-lo)/(d:ℝ)))/Real.log (hi/(d:ℝ)) :=
        div_le_div_of_nonneg_left (mul_nonneg (by linarith) hh.le) hlogpos hlog
      _ ≤ _ := hprime _ hXP _ hh hhX hnear
  · simp [hkeep]

/-- Full retained two-sign count, with all lengths real, no rounding or
endpoint losses hidden. The prime count is the actual finite prime-card
sum; a separate lemma identifies disjoint signed integer images. -/
theorem uniform_signed_count {δ : ℝ} (hδ : 0<δ) (hδ1 : δ≤1) :
    ∃ P₀ : ℝ, 2≤P₀ ∧ ∀ P : ℝ, P₀≤P →
      ∀ L R e B s : ℝ, ∀ d : ℕ, 0<d → 0<e → 2*e≤R-L →
        max R (-L)≤B → 0<B → 0<s → B≤P^s → P<e/(d:ℝ) →
        P^(-(1/100):ℝ)≤e/B →
        (1-δ)*(R-L-6*e)/((d:ℝ)*s*Real.log P)≤
          ((posPrimes L R e d).card:ℝ)+((negPrimes L R e d).card:ℝ) := by
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp (near_full_prime_count δ hδ)
  refine ⟨max 2 X₀,le_max_left _ _,?_⟩
  intro P hP L R e B s d hd he hI hmax hB hs hBP hcut hratio
  have hP1 : 1<P := by linarith [le_max_left (2:ℝ) X₀]
  have hpr (X : ℝ) (hXP : P<X) := hX₀ X ((le_max_right _ _).trans (hP.trans hXP.le))
  have hp := component_lower (lo:=posLo L R e) (hi:=posHi L R e) (d:=d) hδ.le hδ1 hP1 hs hd he (le_max_right _ _)
    (show posHi L R e≤B by unfold posHi; linarith [(le_max_left R (-L)).trans hmax])
    hcut hB hBP hratio hpr
  have hn := component_lower (lo:=negLo L R e) (hi:=negHi L R e) (d:=d) hδ.le hδ1 hP1 hs hd he (le_max_right _ _)
    (show negHi L R e≤B by unfold negHi; linarith [(le_max_right R (-L)).trans hmax])
    hcut hB hBP hratio hpr
  have hret := retained_total L R e he.le hI
  have hden : 0<(d:ℝ)*s*Real.log P := mul_pos (mul_pos (by exact_mod_cast hd) hs) (Real.log_pos hP1)
  have hmul := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hret (sub_nonneg.mpr hδ1)) hden.le
  rw [mul_add,add_div] at hmul
  exact hmul.trans (add_le_add hp hn)

/-- Distinct smooth d<P cannot overlap when multiplied by one true
prime p>P. This is the precise no-double-counting needed for m/d₀. -/
theorem unique_divisor_prime {P : ℝ} {d d' p p' : ℕ}
    (_hd : 0<d) (hd' : 0<d') (hp : p.Prime) (hp' : p'.Prime)
    (_hds : (d:ℝ)<P) (hd's : (d':ℝ)<P)
    (hpl : P<(p:ℝ)) (_hp'l : P<(p':ℝ)) (he : d*p=d'*p') :
    d=d' ∧ p=p' := by
  have hpdiv : p∣d'*p' := he ▸ dvd_mul_left p d
  have hpp : p=p' := by
    rcases hp.dvd_mul.mp hpdiv with hh | hh
    · have hle := Nat.le_of_dvd hd' hh
      have hle' : (p:ℝ)≤d' := by exact_mod_cast hle
      linarith
    · exact (Nat.prime_dvd_prime_iff_eq hp hp').mp hh
  subst p'
  exact ⟨mul_right_cancel₀ hp.ne_zero he,rfl⟩

#print axioms retained_total
#print axioms divided_geometry
#print axioms pos_prime_sound
#print axioms neg_prime_sound
#print axioms uniform_signed_count
#print axioms unique_divisor_prime
end
end DotJac20261227.StopGeometry177
