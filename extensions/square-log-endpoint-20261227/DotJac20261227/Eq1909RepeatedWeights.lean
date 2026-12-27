import DotJac20261227.Eq1907LongWeights
import DotJac20261227.DayInnerMass1908

namespace DotJac20261227.Eq1909RepeatedWeights
open Set Finset Filter Real
open scoped BigOperators Topology
open OAI.Erdos970 ErdosPrimeInputs.HarmonicPrimeMeasure
open DotJac20261227.Eq1907LongWeights
open DotJac20261227.Eq1908SelectedCells
noncomputable section
local instance : ∀ p:Prop, Decidable p:=Classical.propDecidable

/-- An actual selected set uses a given mesh label twice, at distinct primes. -/
def repeated (lab:ℕ→ℕ) (S:Finset ℕ):Prop:=
  ∃ p∈S,∃q∈S,p≠q ∧ lab p=lab q

def pairs (Q:Finset ℕ) (lab:ℕ→ℕ):Finset (ℕ×ℕ):=
  (Q.product Q).filter (fun a=>a.1≠a.2 ∧ lab a.1=lab a.2)

def pairWeight (a:ℕ×ℕ):ℝ:=(1/(a.1:ℝ))*(1/(a.2:ℝ))

def sameCellMass (Q:Finset ℕ) (lab:ℕ→ℕ) (p:ℕ):ℝ:=
  ∑q ∈ Q.filter (fun q=>lab q=lab p),1/(q:ℝ)

lemma pairWeight_nonneg (a:ℕ×ℕ):0≤pairWeight a:=by unfold pairWeight; positivity

lemma unmarked_weight (S:Finset ℕ) {p q:ℕ} (hp:p∈S) (hq:q∈S) (hne:p≠q):
    rawWeight S = pairWeight (p,q)*rawWeight ((S.erase p).erase q) := by
  have hq':q∈S.erase p:=mem_erase.mpr ⟨hne.symm,hq⟩
  unfold rawWeight pairWeight
  calc
    _ = (∏ a ∈ S.erase p,1/(a:ℝ))*(1/(p:ℝ)) :=
      (Finset.prod_erase_mul S (fun a:ℕ=>1/(a:ℝ)) hp).symm
    _ = ((∏ a ∈ (S.erase p).erase q,1/(a:ℝ))*(1/(q:ℝ)))*(1/(p:ℝ)) := by
      rw [Finset.prod_erase_mul _ _ hq']
    _ = _ := by ring

/-- Fix two genuinely distinct, marked primes and delete only those two
marks. The resulting unmarked-subset map is injective, so the mass is
bounded by the unrestricted weighted powerset without any multiplicity loss. -/
theorem marked_pair_mass (Q:Finset ℕ) (p q:ℕ) (hne:p≠q):
    (∑S ∈ Q.powerset.filter (fun S=>p∈S ∧ q∈S),rawWeight S)≤
      pairWeight (p,q)*Real.exp (harmonicTotal Q) := by
  classical
  let A:=Q.powerset.filter (fun S=>p∈S ∧ q∈S)
  let e:=fun S:Finset ℕ=>(S.erase p).erase q
  have restore (S:Finset ℕ) (hS:S∈A):insert p (insert q (e S))=S:=by
    obtain ⟨hp,hq⟩:p∈S ∧ q∈S:=(mem_filter.mp hS).2
    have hq':q∈S.erase p:=mem_erase.mpr ⟨hne.symm,hq⟩
    dsimp [e]
    rw [insert_erase hq',insert_erase hp]
  have he:Set.InjOn e ↑A:=by
    intro S hS T hT heq
    exact (restore S hS).symm.trans ((congrArg (fun U=>insert p (insert q U)) heq).trans (restore T hT))
  have hs:A.image e ⊆ Q.powerset:=by
    intro S hS
    obtain ⟨T,hT,rfl⟩:=mem_image.mp hS
    exact mem_powerset.mpr ((erase_subset _ _).trans ((erase_subset _ _).trans (mem_powerset.mp (mem_filter.mp hT).1)))
  have hsum:(∑S ∈ A,rawWeight (e S))≤∑S ∈ Q.powerset,rawWeight S:=by
    rw [←Finset.sum_image he]
    exact sum_le_sum_of_subset_of_nonneg hs (fun S _ _=>rawWeight_nonneg S)
  have hb:(∑S ∈ Q.powerset,rawWeight S)≤Real.exp (harmonicTotal Q):=by
    simpa only [one_pow,one_mul] using tilted_weight_bound Q (t:=1) (by norm_num)
  change (∑S ∈ A,rawWeight S)≤_
  calc
    _ = pairWeight (p,q)*∑S ∈ A,rawWeight (e S) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro S hS
      exact unmarked_weight S (mem_filter.mp hS).2.1 (mem_filter.mp hS).2.2 hne
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsum.trans hb) (pairWeight_nonneg _)

/-- Exact union upper bound over all actual marked pairs. Multiple equal
labels only overcount; they can never cause a missing exceptional history. -/
theorem repeated_mass_union (Q:Finset ℕ) (lab:ℕ→ℕ):
    (∑S ∈ Q.powerset.filter (repeated lab),rawWeight S) ≤
      (∑a ∈ pairs Q lab,pairWeight a)*Real.exp (harmonicTotal Q) := by
  classical
  rw [Finset.sum_filter]
  calc
    _ ≤ ∑S ∈ Q.powerset,∑a ∈ pairs Q lab,if a.1∈S ∧ a.2∈S then rawWeight S else 0 := by
      apply sum_le_sum
      intro S hS
      by_cases hrep:repeated lab S
      · rw [ite_eq_left hrep]
        obtain ⟨p,hp,q,hq,hne,hlab⟩:=hrep
        have hs:=mem_powerset.mp hS
        have hpq:(p,q)∈pairs Q lab:=mem_filter.mpr ⟨mem_product.mpr ⟨hs hp,hs hq⟩,hne,hlab⟩
        have hsingle:=Finset.single_le_sum
          (f:=fun a:ℕ×ℕ=>if a.1∈S ∧ a.2∈S then rawWeight S else 0)
          (fun a _=>by split <;> simp_all only [le_refl,rawWeight_nonneg]) hpq
        simpa only [ite_eq_left (show p∈S ∧ q∈S from ⟨hp,hq⟩)] using hsingle
      · rw [ite_eq_right hrep]
        exact sum_nonneg (fun a _=>by split <;> simp_all only [le_refl,rawWeight_nonneg])
    _ = ∑a ∈ pairs Q lab,∑S ∈ Q.powerset.filter (fun S=>a.1∈S ∧ a.2∈S),rawWeight S := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro a _
      rw [Finset.sum_filter]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      apply sum_le_sum
      intro a ha
      exact marked_pair_mass Q a.1 a.2 (mem_filter.mp ha).2.1

/-- Same-label pair mass bounded by the true one-cell mass envelope,
uniformly in the (arbitrary finite) actual prime pool. -/
theorem pair_mass_bound (Q:Finset ℕ) (lab:ℕ→ℕ) (cap:ℝ)
    (hcap:∀p∈Q,sameCellMass Q lab p≤cap):
    (∑a ∈ pairs Q lab,pairWeight a)≤harmonicTotal Q * cap := by
  classical
  calc
    _ ≤ ∑a ∈ (Q.product Q).filter (fun a=>lab a.2=lab a.1),pairWeight a := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro a ha
        exact mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.2.symm⟩
      · intro a _ _; exact pairWeight_nonneg a
    _ = ∑p ∈ Q,(1/(p:ℝ))*sameCellMass Q lab p := by
      rw [sum_filter]
      change (∑ a ∈ Q ×ˢ Q,if lab a.2=lab a.1 then pairWeight a else 0)=_
      rw [Finset.sum_product]
      apply sum_congr rfl
      intro p hp
      rw [sameCellMass,sum_filter,mul_sum]
      apply sum_congr rfl
      intro q hq
      dsimp [pairWeight]
      split <;> simp_all
    _ ≤ _ := by
      rw [harmonicTotal,Finset.sum_mul]
      apply sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_left (hcap p hp) (by positivity)

theorem repeated_mass_bound (Q:Finset ℕ) (lab:ℕ→ℕ) (cap:ℝ)
    (hcap:∀p∈Q,sameCellMass Q lab p≤cap):
    (∑S ∈ Q.powerset.filter (repeated lab),rawWeight S) ≤
      (harmonicTotal Q*cap)*Real.exp (harmonicTotal Q) :=
  (repeated_mass_union Q lab).trans (mul_le_mul_of_nonneg_right
    (pair_mass_bound Q lab cap hcap) (Real.exp_pos _).le)

/-- Actual outer/inner cell mass, including the original variable-width
log grid. All endpoint/width hypotheses are those of (1908);
the left endpoint lower bound is whichever true regime is in use. -/
theorem outer_or_inner_cell_cap {δ:ℝ} (hδ:0<δ):
    ∀ᶠ w:ℝ in atTop,∀ a b:ℝ, (w^δ≤a ∨ (Real.log w)^4≤a) →
      a≤b → w^(-20:ℝ)/2≤(b-a)*Real.log w →
      (b-a)*Real.log w≤w^(-20:ℝ) → b*Real.log w≤w →
      harmonicTotal (actualBin w a b)≤2*w^(-20:ℝ)/Real.log w := by
  filter_upwards [Eq1908PrimeCells.actual_cell_relative hδ (A:=0) (by norm_num),
    DayInnerMass1908.inner_cell_relative (A:=0) (by norm_num),
    eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ)] with w houter hinner hw hv1
  intro a b hlow hab hmin hmax hend
  have hw0:=zero_lt_one.trans hw
  have hv:=Real.log_pos hw
  have ha1:1≤a:=by
    rcases hlow with h|h
    · exact (Real.one_le_rpow hw.le hδ.le).trans h
    · exact (one_le_pow₀ hv1 (n:=4)).trans h
  have ha0:=zero_lt_one.trans_le ha1
  have hb0:=ha0.trans_le hab
  have he:|harmonicMass w false true a b-(Real.log b-Real.log a)|≤(Real.log b-Real.log a):=by
    rcases hlow with h|h
    · simpa only [neg_zero,Real.rpow_zero,one_mul] using houter a b h hab hmin hend
    · simpa only [neg_zero,Real.rpow_zero,one_mul] using hinner a b h hab hmin hend
  have hvol:Real.log b-Real.log a≤b-a:=by
    have hd:=Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    rw [Real.log_div hb0.ne' ha0.ne'] at hd
    calc
      _ ≤ b/a-1 := hd
      _ = (b-a)/a := by field_simp
      _ ≤ b-a :=div_le_self (sub_nonneg.mpr hab) ha1
  rw [harmonicTotal,actualBin_mass]
  calc
    _ ≤ 2*(b-a) := by linarith [(abs_le.mp he).2]
    _ ≤ _ := (le_div_iff₀ hv).mpr (by nlinarith only [hmax])

/-- Derive the single-cell cap for the actual selected-prime pool, not a
surrogate box law: the actual membership assignment gives the inclusion.
Used for both the outer and the inner trace regimes. -/
theorem same_cell_actual_cap {δ:ℝ} (hδ:0<δ):
    ∀ᶠ w:ℝ in atTop,∀ Q:Finset ℕ,∀ lab:ℕ→ℕ,∀ a b:ℕ→ℝ,
      (∀p∈Q,(w^δ≤a (lab p) ∨ (Real.log w)^4≤a (lab p)) ∧
        a (lab p)≤b (lab p) ∧
        w^(-20:ℝ)/2≤(b (lab p)-a (lab p))*Real.log w ∧
        (b (lab p)-a (lab p))*Real.log w≤w^(-20:ℝ) ∧ b (lab p)*Real.log w≤w ∧
        p∈actualBin w (a (lab p)) (b (lab p))) →
      ∀p∈Q,sameCellMass Q lab p≤2*w^(-20:ℝ)/Real.log w := by
  filter_upwards [outer_or_inner_cell_cap hδ] with w hc
  intro Q lab a b h p hp
  obtain ⟨hl,hab,hmin,hmax,hend,_⟩:=h p hp
  have hs:Q.filter (fun q=>lab q=lab p) ⊆ actualBin w (a (lab p)) (b (lab p)):=by
    intro q hq
    obtain ⟨hq,hql⟩:=mem_filter.mp hq
    have hmem: q∈actualBin w (a (lab q)) (b (lab q)):=(h q hq).2.2.2.2.2
    simpa only [hql] using hmem
  calc
    sameCellMass Q lab p≤harmonicTotal (actualBin w (a (lab p)) (b (lab p))):=by
      apply sum_le_sum_of_subset_of_nonneg hs
      intro q _ _;positivity
    _≤_:=hc _ _ hl hab hmin hmax hend

/-- Conservative explicit original power saving for the repeated-cell
exceptional mass, with no assumptions on the number of paths or cells. -/
theorem repeated_power_bound (Q:Finset ℕ) (lab:ℕ→ℕ) {w:ℝ} (hw:1<w)
    (hH:harmonicTotal Q≤3*Real.log w)
    (hcap:∀p∈Q,sameCellMass Q lab p≤2*w^(-20:ℝ)/Real.log w):
    (∑S ∈ Q.powerset.filter (repeated lab),rawWeight S)≤6*w^(-17:ℝ) := by
  have hw0:=zero_lt_one.trans hw
  have hv:=Real.log_pos hw
  have hE:Real.exp (harmonicTotal Q)≤w^(3:ℝ):=by
    rw [Real.rpow_def_of_pos hw0]
    exact Real.exp_le_exp.mpr (by linarith)
  have hC:0≤2*w^(-20:ℝ)/Real.log w:=by positivity
  calc
    _ ≤ (harmonicTotal Q*(2*w^(-20:ℝ)/Real.log w))*Real.exp (harmonicTotal Q):=
      repeated_mass_bound Q lab _ hcap
    _ ≤ ((3*Real.log w)*(2*w^(-20:ℝ)/Real.log w))*w^(3:ℝ):=by
      exact mul_le_mul (mul_le_mul_of_nonneg_right hH hC) hE (Real.exp_pos _).le (by positivity)
    _ = 6*w^(-17:ℝ):=by
      calc
        _ = 6*(w^(-20:ℝ)*w^(3:ℝ)) := by field_simp [hv.ne'];ring
        _ = _ := by rw [←Real.rpow_add hw0];norm_num

/-- All repeated-cell actual visited histories, in either regime, as a
direct application of real selected-set injection and both PNT cell bounds. -/
theorem actual_repeated_visited {δ:ℝ} (hδ:0<δ):
    ∀ᶠ w:ℝ in atTop,∀ u v:ℝ,1≤u → u≤v → v≤w/Real.log w →
      ∀Q:Finset ℕ,Q⊆actualBin w u v →
      ∀lab:ℕ→ℕ,∀a b:ℕ→ℝ,
      (∀p∈Q,(w^δ≤a (lab p) ∨ (Real.log w)^4≤a (lab p)) ∧
        a (lab p)≤b (lab p) ∧
        w^(-20:ℝ)/2≤(b (lab p)-a (lab p))*Real.log w ∧
        (b (lab p)-a (lab p))*Real.log w≤w^(-20:ℝ) ∧ b (lab p)*Real.log w≤w ∧
        p∈actualBin w (a (lab p)) (b (lab p))) →
      ∀{ι:Type} (F:Finset ι) (sel:ι→Finset ℕ),
      (∀x∈F,sel x⊆Q) → Set.InjOn sel ↑F →
      (∑x∈F.filter (fun x=>repeated lab (sel x)),rawWeight (sel x))≤6*w^(-17:ℝ) := by
  filter_upwards [actual_active_total,same_cell_actual_cap hδ,eventually_gt_atTop (1:ℝ)] with w hH hC hw
  intro u v hu huv hv Q hQ lab a b hgeom ι F sel hF hi
  let G:=F.filter (fun x=>repeated lab (sel x))
  have hg:∀x∈G,sel x⊆Q:=fun x hx=>hF x (mem_filter.mp hx).1
  have hinj:Set.InjOn sel ↑G:=hi.mono (by intro x hx;exact (mem_filter.mp hx).1)
  have hbad:∀x∈G,repeated lab (sel x):=fun x hx=>(mem_filter.mp hx).2
  exact (selected_family_bound G sel Q (repeated lab) hg hinj hbad).trans
    (repeated_power_bound Q lab hw (by linarith [hH u v hu huv hv Q hQ,Real.log_pos hw]) (hC Q lab a b hgeom))

end
end DotJac20261227.Eq1909RepeatedWeights
