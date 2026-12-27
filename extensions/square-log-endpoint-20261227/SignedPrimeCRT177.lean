import SignedPrimeSieve177

open Finset
namespace JacobsthalQueue.SignedPrimeCRT177
open SignedPrimeSieve177
noncomputable section
open scoped Classical Function
set_option autoImplicit false

theorem hit_iff_all (E D:Finset ℕ) (a:ℕ→ℕ) (p:ℕ) (hD:D⊆E)
    (hE:∀t∈E,t.Prime) :
    (∏ t∈D,t)∣hitProduct E a p ↔ ∀t∈D,p≡a t [MOD t] := by
  classical
  constructor
  · intro hd t ht
    have hdiv := (dvd_prod_of_mem (fun t:ℕ=>t) ht).trans hd
    obtain ⟨u,hu,hdu⟩:= (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp (hE t (hD ht))) _).mp hdiv
    have heq := (Nat.prime_dvd_prime_iff_eq (hE t (hD ht)) (hE u (mem_filter.mp hu).1)).mp hdu
    subst u
    exact (mem_filter.mp hu).2
  · intro h
    apply prod_dvd_prod_of_subset
    intro t ht
    exact mem_filter.mpr ⟨hD ht,h t ht⟩

theorem product_modeq (D:Finset ℕ) (hD:∀t∈D,t.Prime) (x y:ℕ) :
    x≡y [MOD ∏t∈D,t] ↔ ∀t∈D,x≡y [MOD t] := by
  have hpair : D.toList.Pairwise (Nat.Coprime on id) := by
    rw [List.pairwise_iff_forall_sublist]
    intro p q hsub
    have hp : p∈D := mem_toList.mp (hsub.subset (by simp))
    have hq : q∈D := mem_toList.mp (hsub.subset (by simp))
    have hnd := D.nodup_toList.sublist hsub
    have hpq : p≠q := by simpa using hnd
    exact (hD p hp).coprime_iff_not_dvd.mpr (fun hh=>hpq ((Nat.prime_dvd_prime_iff_eq (hD p hp) (hD q hq)).mp hh))
  simpa only [List.map_id,Finset.prod_toList,mem_toList,id_eq] using
    (Nat.modEq_list_map_prod_iff (a:=x) (b:=y) hpair)

theorem crt_class (D:Finset ℕ) (hD:∀t∈D,t.Prime) (Q r:ℕ) (a:ℕ→ℕ)
    (_hQ:0<Q) (hc:∀t∈D,Q.Coprime t) :
    ∃ b:ℕ,∀x:ℕ,x≡b [MOD Q*(∏t∈D,t)] ↔
      x≡r [MOD Q]∧∀t∈D,x≡a t [MOD t] := by
  have hn (t:ℕ) (ht:t∈D):t≠0 := (hD t ht).ne_zero
  have hp : Set.Pairwise (↑D:Set ℕ) (Nat.Coprime on id) := by
    intro p hp q hq hne
    exact (hD p hp).coprime_iff_not_dvd.mpr (fun hh=>hne ((Nat.prime_dvd_prime_iff_eq (hD p hp) (hD q hq)).mp hh))
  let z:=Nat.chineseRemainderOfFinset a id D hn hp
  have hcprod:Q.Coprime (∏t∈D,t) := Nat.coprime_prod_right_iff.mpr hc
  let b:=Nat.chineseRemainder hcprod r z
  refine ⟨b,?_⟩
  intro x
  rw [←Nat.modEq_and_modEq_iff_modEq_mul hcprod]
  constructor
  · rintro ⟨hx,hy⟩
    refine ⟨hx.trans b.property.1,?_⟩
    intro t ht
    exact ((product_modeq D hD _ _).mp (hy.trans b.property.2) t ht).trans (z.property t ht)
  · rintro ⟨hx,hy⟩
    refine ⟨hx.trans b.property.1.symm,?_⟩
    have hh : x≡z [MOD ∏t∈D,t] :=
      (product_modeq D hD _ _).mpr fun t ht=>(hy t ht).trans (z.property t ht).symm
    exact hh.trans b.property.2.symm

/-- Actual log-weighted prime count in one progression and subinterval. -/
def thetaAP (X H m r:ℕ) : ℝ :=
  ∑p∈(Ioc (X-H) X).filter (fun p=>p.Prime∧p≡r [MOD m]),Real.log (p:ℝ)

/-- Each divisor-hit count of the signed lower sieve is exactly a sum of
actual AP counts, with one CRT modulus Q·d per permitted Q-class. -/
theorem weightedHit_AP (X H Q:ℕ) (A E D:Finset ℕ) (a:ℕ→ℕ)
    (hD:D⊆E) (hE:∀t∈E,t.Prime) (hQ:0<Q) (hc:∀t∈D,Q.Coprime t)
    (hA:∀r∈A,r<Q) :
    ∃ b:ℕ→ℕ,weightedHit (primesIn X H Q A) E a (∏t∈D,t) =
        ∑r∈A,thetaAP X H (Q*(∏t∈D,t)) (b r) := by
  classical
  have Hcrt (r:ℕ):∃ b:ℕ,∀x:ℕ,x≡b [MOD Q*(∏t∈D,t)] ↔
      x≡r [MOD Q]∧∀t∈D,x≡a t [MOD t] :=
    crt_class D (fun t ht=>hE t (hD ht)) Q r a hQ hc
  choose b hb using Hcrt
  refine ⟨b,?_⟩
  let P:=(primesIn X H Q A).filter (fun p=>(∏t∈D,t)∣hitProduct E a p)
  have hmap:(P:Set ℕ).MapsTo (fun p=>p%Q) A := fun p hp=>(mem_filter.mp (mem_filter.mp hp).1).2.2
  unfold weightedHit
  change (∑p∈P,Real.log (p:ℝ))=_
  rw [←sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro r hr
  unfold thetaAP
  congr 1
  ext p
  simp only [P,primesIn,mem_filter,mem_Ioc]
  rw [hit_iff_all E D a p hD hE,hb r p]
  change (((X-H<p∧p≤X)∧p.Prime∧p%Q∈A)∧(∀t∈D,p≡a t [MOD t]))∧p%Q=r ↔
    (X-H<p∧p≤X)∧p.Prime∧p%Q=r%Q∧∀t∈D,p≡a t [MOD t]
  rw [Nat.mod_eq_of_lt (hA r hr)]
  constructor
  · rintro ⟨⟨⟨hI,hp,_⟩,hd⟩,he⟩
    exact ⟨hI,hp,he,hd⟩
  · rintro ⟨hI,hp,he,hd⟩
    exact ⟨⟨⟨hI,hp,he.symm ▸ hr⟩,hd⟩,he⟩

end
end JacobsthalQueue.SignedPrimeCRT177
