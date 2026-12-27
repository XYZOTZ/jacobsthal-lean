import DotJac20261227.StopJointLower177
import DotJac20261227.StopSourceUnits177
import OAI.NumberTheory.Jacobsthal.Estimates.SquarefreeHarmonic

open Finset
open scoped BigOperators Classical
namespace DotJac20261227.StopActualTUpper177
open StopJointLower177 StopSourceUnits177 StoppedCongruence177
open OAI.Erdos970.NumberTheoryLean
noncomputable section

/-- True hypothetic T_p has an injective index in a complete actual
residue-sieved interval of length floor(Y/(p q'))+1. This handles the
integer endpoints rather than pretending the real J_p is integral. -/
theorem actualT_le_cutoff (Q Y P p q' : ℕ) (A : ℤ) (a : ℕ→ℤ)
    (hQ : 0<Q) (hQP : Q<P) (hp : p.Prime) (hpP : P≤p) (hq : 0<q')
    (hqmin : ∀ t∈q'.primeFactors,P≤t) :
    ∃ r : ℕ→ℕ,(actualT Q Y P p q' A a).card≤
      (LargePrimeDeletion.cutoffSurvivors (Y/(p*q')+1) (P-1) r).card := by
  let T := actualT Q Y P p q' A a
  let D := p*q'
  have hD : 0<D := Nat.mul_pos hp.pos hq
  let _ : NeZero D := ⟨hD.ne'⟩
  by_cases hT : T.Nonempty
  · obtain ⟨n0,hn0⟩ := hT
    have hQp : Q.Coprime p := Nat.coprime_of_dvd (fun t ht htQ htp ↦ by
      have htP := (Nat.le_of_dvd hQ htQ).trans_lt hQP
      have htEq := (Nat.prime_dvd_prime_iff_eq ht hp).mp htp
      omega)
    have hQq : Q.Coprime q' := Nat.coprime_of_dvd (fun t ht htQ ↦
      small_not_dvd hq ht ((Nat.le_of_dvd hQ htQ).trans_lt hQP) hqmin)
    have hQD : Q.Coprime D := hQp.mul_right hQq
    obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime Q D).mpr hQD
    have hn0nonneg : 0≤n0 := by have := (mem_Icc.mp (mem_filter.mp hn0).1).1; omega
    let b := n0.toNat%D
    have hhit (n : ℤ) (hn : n∈T) : (Q:ZMod D)*(n:ZMod D)=(A:ZMod D) := by
      have hd := (mem_filter.mp hn).2.1
      have hd' : (D:ℤ) ∣ (Q:ℤ)*n-A := by simpa [D,Nat.cast_mul] using hd
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd'
      push_cast at hz
      exact sub_eq_zero.mp hz
    have hmod (n : ℤ) (hn : n∈T) : n.toNat%D=b := by
      have h1 := hhit n hn
      have h2 := hhit n0 hn0
      have he := h1.trans h2.symm
      rw [←hu] at he
      have hh := congrArg (fun x : ZMod D ↦ ((u⁻¹:(ZMod D)ˣ):ZMod D)*x) he
      have hcast : (n:ZMod D)=(n0:ZMod D) := by simpa [←mul_assoc] using hh
      have hnnonneg : 0≤n := by have := (mem_Icc.mp (mem_filter.mp hn).1).1; omega
      have hnat : (n.toNat:ZMod D)=(n0.toNat:ZMod D) := by
        have hncast : (n.toNat:ZMod D)=(n:ZMod D) := by
          calc
            _ = ((n.toNat:ℤ):ZMod D) := by rw [Int.cast_natCast]
            _ = _ := by rw [Int.toNat_of_nonneg hnnonneg]
        have h0cast : (n0.toNat:ZMod D)=(n0:ZMod D) := by
          calc
            _ = ((n0.toNat:ℤ):ZMod D) := by rw [Int.cast_natCast]
            _ = _ := by rw [Int.toNat_of_nonneg hn0nonneg]
        exact hncast.trans (hcast.trans h0cast.symm)
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hnat
    let f : ℤ→ℕ := fun n ↦ n.toNat/D
    have hrepr (n : ℤ) (hn : n∈T) : n=(b:ℤ)+(f n:ℤ)*(D:ℤ) := by
      have hh := Nat.mod_add_div n.toNat D
      rw [hmod n hn] at hh
      have hnnonneg : 0≤n := by have := (mem_Icc.mp (mem_filter.mp hn).1).1; omega
      have he : n.toNat=b+f n*D := by simpa [f,Nat.mul_comm] using hh.symm
      have hei : (n.toNat:ℤ)=(b:ℤ)+(f n:ℤ)*(D:ℤ) := by exact_mod_cast he
      rwa [Int.toNat_of_nonneg hnnonneg] at hei
    have hinj : Set.InjOn f T := by
      intro n hn n' hn' hh
      rw [hrepr n hn,hrepr n' hn',hh]
    have hDt (t : ℕ) (ht : t.Prime) (hlt : t<P) : IsUnit (D:ZMod t) := by
      have h1 := (Nat.coprime_primes hp ht).mpr (ne_of_gt (hlt.trans_le hpP))
      have h2 := (ht.coprime_iff_not_dvd.mpr (small_not_dvd hq ht hlt hqmin)).symm
      exact (ZMod.isUnit_iff_coprime D t).mpr (h1.mul_left h2)
    have hchoose (t : ℕ) (ht : t.Prime ∧ t<P) : ∃ r : Fin t,∀ k : ℕ,
        (((b:ℤ)+(k:ℤ)*(D:ℤ):ℤ):ZMod t)=(a t:ZMod t) ↔ k%t=r.val := by
      let _ : NeZero t := ⟨ht.1.ne_zero⟩
      exact unit_affine_forbidden (b:ℤ) (D:ℤ) (a t) (by
        simpa only [Int.cast_natCast] using hDt t ht.1 ht.2)
    choose g hg using hchoose
    let r : ℕ→ℕ := fun t ↦ if ht : t.Prime ∧ t<P then (g t ht).val else 0
    refine ⟨r,?_⟩
    have hsub : T.image f⊆LargePrimeDeletion.cutoffSurvivors (Y/D+1) (P-1) r := by
      intro k hk
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
      apply LargePrimeDeletion.mem_cutoffSurvivors.mpr
      have hnI := mem_Icc.mp (mem_filter.mp hn).1
      have hnle : n.toNat≤Y := by
        have hnn : 0≤n := by omega
        exact_mod_cast (show (n.toNat:ℤ)≤Y by rw [Int.toNat_of_nonneg hnn]; exact hnI.2)
      refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hnle),?_⟩
      intro t ht htz
      have htP : t<P := by omega
      have ht' : t.Prime ∧ t<P := ⟨ht,htP⟩
      have havoid := (mem_filter.mp hn).2.2 t ht htP
      rw [hrepr n hn] at havoid
      have hmod := (hg t ht' (f n))
      intro heq
      have hr : r t=(g t ht').val := by simp [r,ht']
      rw [hr,Nat.mod_eq_of_lt (g t ht').isLt] at heq
      exact havoid (hmod.mpr heq)
    calc
      T.card = (T.image f).card := (card_image_of_injOn hinj).symm
      _≤_ := card_le_card hsub
  · refine ⟨fun _ ↦ 0,?_⟩
    have hzero : T.card=0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hT)
    rw [hzero]
    exact Nat.zero_le _

#print axioms actualT_le_cutoff
end
end DotJac20261227.StopActualTUpper177
