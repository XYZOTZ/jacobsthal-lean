import DotJac20261227.DayActualMesh170
import DotJac20261227.MorningBetaMesh170

open Real Finset JacobsthalQueue.Cell
open JacobsthalQueue.FinalBridge226
namespace DotJac20261227.DayThinCutoffs170
open DotJac20261227.DayActualMesh170
noncomputable section
open Classical

/-- Exactly the closed outer interval of primes U<p≤z. -/
def outer (u z : ℕ) := z.primesLE.filter (u<·)

theorem cover {u z : ℕ} (h : u≤z) : u.primesLE∪outer u z=z.primesLE := by
  apply Finset.ext
  intro q
  simp only [outer,mem_union,mem_filter,Nat.mem_primesLE]
  constructor
  · rintro (⟨hu,hp⟩|⟨hz,_⟩)
    · exact ⟨hu.trans h,hp⟩
    · exact hz
  · intro hz
    rcases le_or_gt q u with hu|hu
    · exact Or.inl ⟨hu,hz.2⟩
    · exact Or.inr ⟨hz,hu⟩

theorem separate (u z : ℕ) : Disjoint u.primesLE (outer u z) := by
  apply disjoint_left.mpr
  intro q hq h'
  exact (not_lt_of_ge (Nat.mem_primesLE.mp hq).1) (mem_filter.mp h').2

theorem strict_cut {u z p : ℕ} (hp : p∈outer u z) :
    u.primesLE∪prBelow (outer u z) p=(p-1).primesLE := by
  obtain ⟨hpz,hpu⟩ := mem_filter.mp hp
  have hle := (Nat.mem_primesLE.mp hpz).1
  apply Finset.ext
  intro q
  simp only [prBelow,outer,mem_union,mem_filter,Nat.mem_primesLE]
  constructor
  · rintro (⟨h,hq⟩|⟨⟨⟨_,hq⟩,_⟩,h⟩)
    · exact ⟨by omega,hq⟩
    · exact ⟨by omega,hq⟩
  · rintro ⟨h,hq⟩
    rcases le_or_gt q u with hh|hh
    · exact Or.inl ⟨hh,hq⟩
    · exact Or.inr ⟨⟨⟨by omega,hq⟩,hh⟩,by omega⟩

theorem closed_cut {u z p : ℕ} (hp : p∈outer u z) :
    u.primesLE∪prBelow (outer u z) (p+1)=p.primesLE := by
  rw [prefix_succ_in hp,Finset.union_insert,strict_cut hp]
  apply Finset.ext
  intro q
  have hprime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  simp only [mem_insert,Nat.mem_primesLE]
  constructor
  · rintro (rfl|⟨h,hq⟩)
    · exact ⟨le_rfl,hprime⟩
    · exact ⟨by omega,hq⟩
  · rintro ⟨h,hq⟩
    rcases eq_or_lt_of_le h with he|hl
    · exact Or.inl he
    · exact Or.inr ⟨by omega,hq⟩

theorem nest_cut (Q : Finset ℕ) {j P : ℕ} (h : j≤P) :
    prBelow (prBelow Q P) j=prBelow Q j := by
  apply Finset.ext
  intro q
  simp only [prBelow,mem_filter]
  constructor
  · exact fun hh=>⟨hh.1.1,hh.2⟩
  · exact fun hh=>⟨⟨hh.1,hh.2.trans_le h⟩,hh.2⟩

theorem beta_true (E v : ℝ) (p : ℕ) : beta E v p.primesLE = 1/(E*v*V (p:ℝ)) := by
  simp only [beta,productV,V,Nat.floor_natCast]

/-- OpenAI dependency's odd-prime module uses a strict natural primeBase.
Its product includes 2 when P>2 despite the namespace name. -/
theorem strict_V_is_primeBase (p : ℕ) :
    V ((p-1:ℕ):ℝ)=DotJac20261227.OddPrimeProduct177.primeBase p := by
  have hset : (p-1).primesLE=DotJac20261227.OddPrimeProduct177.allPrimes p := by
    apply Finset.ext
    intro q
    simp only [DotJac20261227.OddPrimeProduct177.allPrimes,mem_filter,mem_range,Nat.mem_primesLE]
    constructor
    · rintro ⟨hh,hq⟩
      have := hq.pos
      exact ⟨by omega,hq⟩
    · rintro ⟨hh,hq⟩
      exact ⟨by omega,hq⟩
  simp only [V,Nat.floor_natCast,hset,DotJac20261227.OddPrimeProduct177.primeBase,
    DotJac20261227.OddPrimeProduct177.base,one_div]

theorem actual_pair {u z p : ℕ} (E v : ℝ) (hp : p∈outer u z) :
    coord E v u.primesLE (outer u z) p=1/(E*v*V ((p-1:ℕ):ℝ)) ∧
    coord E v u.primesLE (outer u z) (p+1)=1/(E*v*V (p:ℝ)) := by
  simp only [coord,strict_cut hp,closed_cut hp,beta_true,and_self]

/-- On a nonroot row the admissible primes are <P. Since p<P and p+1≤P,
the child cell has unchanged true left/right product coordinates. -/
theorem actual_pair_desc {u z P p : ℕ} (E v : ℝ) (hp : p∈prBelow (outer u z) P) :
    coord E v u.primesLE (prBelow (outer u z) P) p=1/(E*v*V ((p-1:ℕ):ℝ)) ∧
    coord E v u.primesLE (prBelow (outer u z) P) (p+1)=1/(E*v*V (p:ℝ)) := by
  obtain ⟨ho,hlt⟩ := mem_filter.mp hp
  simpa only [coord,nest_cut _ hlt.le,nest_cut _ (Nat.succ_le_iff.mpr hlt)] using actual_pair E v ho

end
end DotJac20261227.DayThinCutoffs170#print axioms DotJac20261227.DayThinCutoffs170.cover
#print axioms DotJac20261227.DayThinCutoffs170.separate
#print axioms DotJac20261227.DayThinCutoffs170.strict_cut
#print axioms DotJac20261227.DayThinCutoffs170.closed_cut
#print axioms DotJac20261227.DayThinCutoffs170.nest_cut
#print axioms DotJac20261227.DayThinCutoffs170.beta_true
#print axioms DotJac20261227.DayThinCutoffs170.strict_V_is_primeBase
#print axioms DotJac20261227.DayThinCutoffs170.actual_pair
#print axioms DotJac20261227.DayThinCutoffs170.actual_pair_desc
