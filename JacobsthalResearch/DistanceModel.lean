import JacobsthalResearch.DistanceSum

open Filter Real Finset JacobsthalResearch.Interval

namespace JacobsthalResearch.Distance
noncomputable section
attribute [local instance] Classical.propDecidable

/-- 给定每个素数的余数，两项距离不能同时落在同一指定类。 -/
def Compatible (a : ℕ → ℤ) (S : Finset ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (S.filter (fun n => Int.ModEq (p:ℤ) n (a p))).card ≤ 1

theorem Compatible.sparse {S : Finset ℤ} {a : ℕ → ℤ} (h : Compatible a S) : Sparse S :=
  fun p hp => ⟨a p,h p hp⟩

theorem Compatible.mono {S U : Finset ℤ} {a : ℕ → ℤ} (h : Compatible a S) (hu : U ⊆ S) :
    Compatible a U := fun p hp =>
  (card_le_card (filter_subset_filter _ hu)).trans (h p hp)

theorem sparse_iff_compatible (S : Finset ℤ) : Sparse S ↔ ∃ a : ℕ → ℤ, Compatible a S := by
  constructor
  · intro hs
    unfold Sparse SparseAt at hs
    choose! a ha using hs
    exact ⟨a,ha⟩
  · rintro ⟨a,ha⟩
    exact ha.sparse

theorem compatible_iff_coprime (n : ℕ) (S : Finset ℤ) :
    Compatible (fun _ => (n:ℤ)) S ↔
      ∀ d ∈ S, ∀ e ∈ S, d ≠ e → Nat.Coprime ((n:ℤ)-d).natAbs ((n:ℤ)-e).natAbs := by
  constructor
  · intro h d hd e he hne
    apply Nat.coprime_of_dvd
    intro p hp h₁ h₂
    rw [← Int.natCast_dvd,← Int.modEq_iff_dvd] at h₁ h₂
    exact hne (card_le_one.mp (h _ hp) d (mem_filter.mpr ⟨hd,h₁⟩) e (mem_filter.mpr ⟨he,h₂⟩))
  · intro h p hp
    apply card_le_one.mpr
    intro d hd e he
    obtain ⟨hd,h₁⟩ := mem_filter.mp hd
    obtain ⟨he,h₂⟩ := mem_filter.mp he
    by_contra hne
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,hp,Int.natCast_dvd.mp h₁.dvd,Int.natCast_dvd.mp h₂.dvd⟩ (h d hd e he hne)

/-- 距离 d 只避开 p ≤ d 的指定类。 -/
def automatic (a : ℕ → ℤ) (d : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p:ℤ) ≤ d → ¬ Int.ModEq (p:ℤ) d (a p)

def automaticSet (T Y : ℕ) (a : ℕ → ℤ) :=
  (Ioc (T:ℤ) (Y:ℤ)).filter (automatic a)

theorem automatic_subset (T Y : ℕ) (a : ℕ → ℤ) :
    automaticSet T Y a ⊆ Ioc (T:ℤ) (Y:ℤ) := filter_subset _ _

theorem automatic_compatible (T Y : ℕ) (a : ℕ → ℤ) : Compatible a (automaticSet T Y a) := by
  intro p hp
  have he (d : ℤ) (hd : d ∈ (automaticSet T Y a).filter (fun d => Int.ModEq (p:ℤ) d (a p))) :
      d = a p % p := by
    obtain ⟨hd,hm⟩ := mem_filter.mp hd
    obtain ⟨hd,ha⟩ := mem_filter.mp hd
    have hl := (mem_Ioc.mp hd).1
    have hu : d < p := lt_of_not_ge (fun h => ha p hp h hm)
    exact (Int.emod_eq_of_lt (by omega) hu).symm.trans hm
  exact card_le_one.mpr (fun d hd e he' => (he d hd).trans (he e he').symm)

def choices (T Y : ℕ) (P : Finset ℤ → Prop) :=
  (Ioc (T:ℤ) (Y:ℤ)).powerset.filter P

def best (T Y : ℕ) (P : Finset ℤ → Prop) := sSup (score '' (choices T Y P : Set (Finset ℤ)))

theorem mem_choices {T Y : ℕ} {P : Finset ℤ → Prop} {S : Finset ℤ} :
    S ∈ choices T Y P ↔ S ⊆ Ioc (T:ℤ) (Y:ℤ) ∧ P S := by
  simp only [choices,mem_filter,mem_powerset]

theorem best_attained {T Y : ℕ} {P : Finset ℤ → Prop} (h : (choices T Y P).Nonempty) :
    ∃ S : Finset ℤ, S ⊆ Ioc (T:ℤ) (Y:ℤ) ∧ P S ∧ score S = best T Y P := by
  obtain ⟨S,hs,hu⟩ := exists_max_image (choices T Y P) score h
  have hh : IsGreatest (score '' (choices T Y P : Set (Finset ℤ))) (score S) := by
    refine ⟨⟨S,hs,rfl⟩,?_⟩
    rintro _ ⟨U,hU,rfl⟩
    exact hu U hU
  exact ⟨S,(mem_choices.mp hs).1,(mem_choices.mp hs).2,hh.csSup_eq.symm⟩

theorem score_le_best {T Y : ℕ} {P : Finset ℤ → Prop} {S : Finset ℤ}
    (hs : S ⊆ Ioc (T:ℤ) (Y:ℤ)) (hp : P S) : score S ≤ best T Y P :=
  le_csSup (((choices T Y P).finite_toSet.image score).bddAbove) ⟨S,mem_choices.mpr ⟨hs,hp⟩,rfl⟩

def M (T Y : ℕ) (a : ℕ → ℤ) := best T Y (Compatible a)
def L (T Y : ℕ) (a : ℕ → ℤ) := score (automaticSet T Y a)
def T_M (T Y : ℕ) := best T Y Sparse
def T_L (T Y : ℕ) := best T Y (fun S => ∃ a : ℕ → ℤ, S = automaticSet T Y a)

theorem M_attained (T Y : ℕ) (a : ℕ → ℤ) :
    ∃ S : Finset ℤ, S ⊆ Ioc (T:ℤ) (Y:ℤ) ∧ Compatible a S ∧ score S = M T Y a :=
  best_attained ⟨∅,mem_choices.mpr ⟨empty_subset _,by simp [Compatible]⟩⟩

theorem T_M_attained (T Y : ℕ) :
    ∃ S : Finset ℤ, S ⊆ Ioc (T:ℤ) (Y:ℤ) ∧ Sparse S ∧ score S = T_M T Y :=
  best_attained ⟨∅,mem_choices.mpr ⟨empty_subset _,fun p _ => ⟨0,by simp⟩⟩⟩

theorem M_le_T_M (T Y : ℕ) (a : ℕ → ℤ) : M T Y a ≤ T_M T Y := by
  obtain ⟨S,hs,hp,he⟩ := M_attained T Y a
  exact he.symm.trans_le (score_le_best hs hp.sparse)

theorem T_M_isGreatest (T Y : ℕ) : IsGreatest (Set.range (M T Y)) (T_M T Y) := by
  constructor
  · obtain ⟨S,hs,hp,he⟩ := T_M_attained T Y
    obtain ⟨a,ha⟩ := (sparse_iff_compatible S).mp hp
    exact ⟨a,le_antisymm (M_le_T_M T Y a) (he.symm.trans_le (score_le_best hs ha))⟩
  · rintro _ ⟨a,rfl⟩
    exact M_le_T_M T Y a

theorem L_le_T_L (T Y : ℕ) (a : ℕ → ℤ) : L T Y a ≤ T_L T Y :=
  score_le_best (P := fun S => ∃ a : ℕ → ℤ, S = automaticSet T Y a)
    (automatic_subset T Y a) ⟨a,rfl⟩

theorem T_L_isGreatest (T Y : ℕ) : IsGreatest (Set.range (L T Y)) (T_L T Y) := by
  constructor
  · let a := fun _ : ℕ => (0:ℤ)
    obtain ⟨S,_,⟨b,rfl⟩,he⟩ := best_attained (P := fun S => ∃ b, S = automaticSet T Y b)
      ⟨_,mem_choices.mpr ⟨automatic_subset T Y a,⟨a,rfl⟩⟩⟩
    exact ⟨b,he⟩
  · rintro _ ⟨a,rfl⟩
    exact L_le_T_L T Y a

end
end JacobsthalResearch.Distance
