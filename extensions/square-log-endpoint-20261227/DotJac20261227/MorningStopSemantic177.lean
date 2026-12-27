import DotJac20261227.MorningStopGroup177
import DotJac20261227.MorningStopTrace177

open Finset
open scoped BigOperators Classical
namespace DotJac20261227.MorningStopSemantic177
open MorningStopTrace177 StopJointLower177 OddPrimeProduct177
noncomputable section

/-- A literal count from the residue-list specification, independent of retagging
the denominator product as an (apparently stronger) divisibility requirement. -/
def nodePopulation (Y P : ℕ) (F : Finset ℕ) (a : ℕ→ℤ) : Finset ℤ :=
  (Icc (1:ℤ) (Y:ℤ)).filter fun n ↦ (∀ t∈F, (n:ZMod t)=(a t:ZMod t)) ∧
    ∀ t : ℕ, t.Prime → t<P → (n:ZMod t)≠(a t:ZMod t)

theorem prime_list_dvd_iff {F : Finset ℕ} {z : ℤ} (hF : ∀ t∈F,t.Prime) :
    ((∏ t∈F,t : ℕ):ℤ) ∣ z ↔ ∀ t∈F,(t:ℤ)∣z := by
  classical
  constructor
  · intro hd t ht
    have h : t ∣ ∏ r∈F,r := Finset.dvd_prod_of_mem (fun r : ℕ ↦ r) ht
    exact dvd_trans (by exact_mod_cast h) hd
  · intro hall
    by_cases hz : z=0
    · simp [hz]
    have hn : z.natAbs ≠ 0 := by simpa using hz
    have hs : F ⊆ z.natAbs.primeFactors := by
      intro t ht
      have hdiv := Int.dvd_natAbs.mpr (hall t ht)
      exact Nat.mem_primeFactors.mpr ⟨hF t ht,by exact_mod_cast hdiv,hn⟩
    have h1 : (∏ t∈F,t) ∣ ∏ t∈z.natAbs.primeFactors,t := Finset.prod_dvd_prod_of_subset F z.natAbs.primeFactors (fun i : ℕ ↦ i) hs
    have h2 := h1.trans (Nat.prod_primeFactors_dvd z.natAbs)
    exact Int.dvd_natAbs.mp (by exact_mod_cast h2)

/-- For each prime, the actual first-hit residue and signed rational congruence
agree precisely, by cancellation of Q modulo that prime. -/
theorem single_actual_hit {t Q : ℕ} {A n : ℤ} {a : ℕ→ℤ}
    (ht : t.Prime) (hQ : 0<Q) (hQt : Q<t) (ha : agrees a (A,Q) t) :
    (n:ZMod t)=(a t:ZMod t) ↔ (t:ℤ)∣(Q:ℤ)*n-A := by
  have hu : IsUnit (Q:ZMod t) := (ZMod.isUnit_iff_coprime Q t).mpr <|
    (ht.coprime_iff_not_dvd.mpr fun hd ↦ (not_le_of_gt hQt) (Nat.le_of_dvd hQ hd)).symm
  have hf := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ha
  change (((Q:ℤ)*a t-A:ℤ):ZMod t)=0 at hf
  push_cast at hf
  have hfa := sub_eq_zero.mp hf
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [sub_eq_zero,←hfa]
  obtain ⟨u,hu'⟩ := hu
  rw [←hu']
  constructor
  · exact congrArg (fun x : ZMod t ↦ (u:ZMod t)*x)
  · intro e
    simpa [←mul_assoc] using congrArg (fun x : ZMod t ↦ ((u⁻¹:(ZMod t)ˣ):ZMod t)*x) e

/-- All actual q' factors are distinct prime positions, separate from the
variable remembered prime. Thus the comparison T_p equals the actual node
population, not just an upper or lower sample of it. -/
theorem actualT_eq_node (Q Y P p : ℕ) (A : ℤ) (a : ℕ→ℤ) (S : Finset ℕ)
    (hpS : p∉S) (hQ : 0<Q) (hmin : ∀ t∈insert p S, t.Prime ∧ Q<t)
    (hag : ∀ t∈insert p S,agrees a (A,Q) t) :
    actualT Q Y P p (∏ t∈S,t) A a = nodePopulation Y P (insert p S) a := by
  ext n
  simp only [actualT,nodePopulation,mem_filter]
  have prodEq : ((∏ t∈insert p S, t : ℕ):ℤ) = (p:ℤ)*((∏ t∈S,t:ℕ):ℤ) := by simp [hpS]
  rw [←prodEq,prime_list_dvd_iff (fun t ht ↦ (hmin t ht).1)]
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  exact forall_congr' fun t ↦ forall_congr' fun ht ↦ (single_actual_hit (hmin t ht).1 hQ (hmin t ht).2 (hag t ht)).symm

/-- A proved reference count lower bound can now be read literally as a sum
over the real first-stop fiber and its original residue-counting nodes.
All assumptions here are already defined actual predicates, not probability
independence assumptions. -/
theorem transfer_to_first_stop_nodes {shape : ℕ→Prop} {rec : ℕ→Option Fraction} {a : ℕ→ℤ} {path : ℕ→ℕ} {i Q n Y P : ℕ} {A : ℤ}
    (B : Finset ℕ) (S : Finset ℕ) (hfirst : firstRecord rec a path i (A,Q) n)
    (hs : firstStop shape rec a path n) (hQ : 0<Q)
    (hsep : ∀ p∈B,p∉S) (hbase : ∀ t∈S,t.Prime ∧ Q<t ∧ agrees a (A,Q) t)
    (hB : ∀ p∈B,p.Prime ∧ Q<p) :
    (∑ p∈B.filter (fun p ↦ agrees a (A,Q) p),((actualT Q Y P p (∏ t∈S,t) A a).card:ℝ)) =
    ∑ p∈B.filter (fun p ↦ firstRecord rec a (replace path i p) i (A,Q) n ∧
        firstStop shape rec a (replace path i p) n), ((nodePopulation Y P (insert p S) a).card:ℝ) := by
  classical
  rw [←firstStop_fiber B hfirst hs]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hb,ha⟩ := mem_filter.mp hp
  have hm (t : ℕ) (ht : t ∈ insert p S) : t.Prime ∧ Q<t := by
    rcases mem_insert.mp ht with rfl|h
    · exact hB _ hb
    · exact ⟨(hbase t h).1,(hbase t h).2.1⟩
  have hc (t : ℕ) (ht : t∈insert p S) : agrees a (A,Q) t := by
    rcases mem_insert.mp ht with rfl|h
    · exact ha
    · exact (hbase t h).2.2
  rw [actualT_eq_node Q Y P p A a S (hsep p hb) hQ hm hc]


/-- Freeze every prime except the remembered position, exactly as in §177.3. -/
def otherPrimes (path : ℕ→ℕ) (n i : ℕ) : Finset ℕ := ((range n).erase i).image path

/-- Literal disjoint segment labels and the one actual stopping witness suffice
to derive all conformity, separation, positive product, minimum factor and
no-duplicates conditions used by the count transfer. -/
theorem actual_path_other_primes {shape : ℕ→Prop} {rec : ℕ→Option Fraction}
    {a : ℕ→ℤ} {path : ℕ→ℕ} {i n Q P : ℕ} {A : ℤ}
    (seg : ℕ→Finset ℕ) (first : firstRecord rec a path i (A,Q) n)
    (hs : firstStop shape rec a path n) (hQP : Q<P)
    (hp : ∀ j<n,(path j).Prime ∧ P≤path j ∧ path j∈seg j)
    (hdis : ∀ j<n, ∀ l<n, j≠l → Disjoint (seg j) (seg l)) :
    let S := otherPrimes path n i
    let q' := ∏ t∈S,t
    (∀ p∈seg i,p∉S) ∧ (∀ t∈S,t.Prime ∧ Q<t ∧ agrees a (A,Q) t) ∧
    0<q' ∧ (∀ t∈q'.primeFactors,P≤t) ∧
    q'=∏ j∈(range n).erase i,path j := by
  classical
  let S := otherPrimes path n i
  let I := (range n).erase i
  have hidx {j : ℕ} (hj : j∈I) : j≠i ∧ j<n := ⟨(mem_erase.mp hj).1,mem_range.mp (mem_erase.mp hj).2⟩
  have hsS {t : ℕ} (ht : t∈S) : ∃ j∈I,path j=t := mem_image.mp ht
  obtain ⟨_,l,g,hf,hall⟩ := hs.1
  obtain ⟨_,rfl⟩ := firstRecord_unique first hf
  have hsep : ∀ p∈seg i,p∉S := by
    intro p hmem hother
    obtain ⟨j,hj,rfl⟩ := hsS hother
    exact disjoint_left.mp (hdis j (hidx hj).2 i first.1 (hidx hj).1) (hp j (hidx hj).2).2.2 hmem
  have hF (t : ℕ) (ht : t∈S) : t.Prime ∧ P≤t ∧ agrees a (A,Q) t := by
    obtain ⟨j,hj,rfl⟩ := hsS ht
    exact ⟨(hp j (hidx hj).2).1,(hp j (hidx hj).2).2.1,hall j (hidx hj).2⟩
  have hpos : 0<∏ t∈S,t := Finset.prod_pos (fun t ht ↦ (hF t ht).1.pos)
  have hmin : ∀ t∈(∏ r∈S,r).primeFactors,P≤t := by
    intro t ht
    have ht' := Nat.mem_primeFactors.mp ht
    obtain ⟨r,hr,hd⟩ := ((Nat.prime_iff.mp ht'.1).dvd_finsetProd_iff id).mp ht'.2.1
    have heq : t=r := (Nat.prime_dvd_prime_iff_eq ht'.1 (hF r hr).1).mp hd
    exact heq ▸ (hF r hr).2.1
  have hinj : Set.InjOn path (I:Set ℕ) := by
    intro j hj l hl he
    by_contra hne
    have d := hdis j (hidx hj).2 l (hidx hl).2 hne
    exact disjoint_left.mp d (hp j (hidx hj).2).2.2 (he ▸ (hp l (hidx hl).2).2.2)
  refine ⟨hsep,fun t ht ↦ ⟨(hF t ht).1,hQP.trans_le (hF t ht).2.1,(hF t ht).2.2⟩,hpos,hmin,?_⟩
  simpa [otherPrimes] using (Finset.prod_image (f:=fun t : ℕ ↦ t) (s:=I) (g:=path) hinj)

#print axioms actual_path_other_primes

#print axioms prime_list_dvd_iff
#print axioms single_actual_hit
#print axioms actualT_eq_node
#print axioms transfer_to_first_stop_nodes
end
end DotJac20261227.MorningStopSemantic177



