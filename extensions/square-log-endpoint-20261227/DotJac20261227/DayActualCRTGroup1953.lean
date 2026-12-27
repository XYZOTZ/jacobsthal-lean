import DotJac20261227.DaySchemeSelection1953
import DotJac20261227.DayActualSlopeRarity1955
import Mathlib

namespace DotJac20261227.DayActualCRTGroup1953
open Finset Filter Real
open scoped BigOperators Classical Topology
open DotJac20261227.DaySchemeSelection1953
open DotJac20261227.Eq1946SmallLiteralSource DotJac20261227.Eq1946SmallUnits
open DotJac20261227.Eq1946SmallClassApproxDraft DotJac20261227.Eq1946ActualRelative
noncomputable section
set_option maxHeartbeats 4000000

/-- The exact finite averaging step, including all tiny groups. -/
theorem dense_group {Q K : Type*} [DecidableEq Q] [Fintype K] [DecidableEq K]
    (S : Finset Q) (key : Q→K) (degree : Q→ℕ) {N c cut : ℝ}
    (hS : 0<S.card) (hN : 0<N) (hc : 0<c) (hcut : 0<cut)
    (hdeg : ∀q∈S,(degree q:ℝ)≤N)
    (hmean : 32*c*N*(S.card:ℝ)≤∑q∈S,(degree q:ℝ))
    (hbudget : (Fintype.card K:ℝ)*cut≤16*c*(S.card:ℝ)) :
    ∃ k : K, cut≤((S.filter (fun q=>key q=k)).card:ℝ) ∧
      2*c*N*((S.filter (fun q=>key q=k)).card:ℝ)≤
      ∑q∈S.filter (fun q=>key q=k),(degree q:ℝ) := by
  let G : K→Finset Q := fun k => S.filter (fun q=>key q=k)
  have hcards : ∑k : K,(G k).card=S.card := by
    simpa only [G,mem_univ,filter_true] using
      (sum_card_fiberwise_eq_card_filter S (univ:Finset K) key)
  have hcardR : ∑k : K,((G k).card:ℝ)=(S.card:ℝ) := by exact_mod_cast hcards
  have hsum : ∑k : K,∑q∈G k,(degree q:ℝ)=∑q∈S,(degree q:ℝ) := by
    simpa only [G,mem_univ,filter_true] using
      (sum_fiberwise_eq_sum_filter S (univ:Finset K) key (fun q=>(degree q:ℝ)))
  by_contra! hn
  have hbound : ∀k : K, ∑q∈G k,(degree q:ℝ) ≤
      2*c*N*((G k).card:ℝ)+N*cut := by
    intro k
    by_cases hlarge : cut≤((G k).card:ℝ)
    · exact (le_of_lt (hn k hlarge)).trans (le_add_of_nonneg_right (mul_nonneg hN.le hcut.le))
    · have hdegSum : ∑q∈G k,(degree q:ℝ)≤((G k).card:ℝ)*N := by
        simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=G k)
          (fun q hq=>hdeg q (mem_filter.mp hq).1)
      have hsmall := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hlarge)) hN.le
      exact (hdegSum.trans (by simpa only [mul_comm cut N] using hsmall)).trans
        (le_add_of_nonneg_left (by positivity))
  have hsumBound : ∑q∈S,(degree q:ℝ)≤2*c*N*(S.card:ℝ)+(Fintype.card K:ℝ)*(N*cut) := by
    calc
      _ = ∑k : K,∑q∈G k,(degree q:ℝ) := hsum.symm
      _ ≤ ∑k : K,(2*c*N*((G k).card:ℝ)+N*cut) := sum_le_sum (fun k _=>hbound k)
      _ = _ := by
        rw [sum_add_distrib,←mul_sum,hcardR]
        simp
  have hbudget' := mul_le_mul_of_nonneg_right hbudget hN.le
  have hpos : 0<c*N*(S.card:ℝ) := by positivity
  nlinarith only [hmean,hsumBound,hbudget',hpos]

def groupKey (M : ℕ) (b : ℕ→ℤ) (q : ℕ) : ZMod M × ZMod M := (q,b q)
def point (b : ℕ→ℤ) (q : ℕ) : ℤ×ℤ := (q,b q)

def degree (P : Finset ℕ) (report : ℕ→ℕ→Prop) (q : ℕ) : ℕ :=
  (P.filter (fun p=>report p q)).card

/-- In a single true CRT residue group, many actual reciprocal-label
points have the required incidence degree. The tiny-group-size budget
and target cardinal bound are explicit scalar premises, not independence. -/
theorem actual_group_rich (P Q : Finset ℕ) (M : ℕ) [NeZero M]
    (b : ℕ→ℤ) (report : ℕ→ℕ→Prop) {c cut target : ℝ}
    (hP : 0<P.card) (hQ : 0<Q.card) (hc : 0<c) (hcut : 0<cut)
    (hmean : 32*c*(P.card:ℝ)*(Q.card:ℝ)≤∑q∈Q,(degree P report q:ℝ))
    (hbudget : (M:ℝ)^2*cut≤16*c*(Q.card:ℝ))
    (htarget : target ≤ c*cut) :
    ∃ qRef ∈ Q, ∃ X : Finset (ℤ×ℤ),
      X ⊆ Q.image (point b) ∧ target≤(X.card:ℝ) ∧
      Set.InjOn Prod.fst (X:Set (ℤ×ℤ)) ∧
      ∀x∈X,∃q∈Q,x=point b q ∧ groupKey M b q=groupKey M b qRef ∧
        c*(P.card:ℝ)≤(degree P report q:ℝ) := by
  have hd : ∀q∈Q,(degree P report q:ℝ)≤(P.card:ℝ) := by
    intro q _
    exact_mod_cast card_filter_le P (fun p=>report p q)
  have hK : (Fintype.card (ZMod M × ZMod M):ℝ)=(M:ℝ)^2 := by
    rw [Fintype.card_prod,ZMod.card]
    push_cast
    ring
  obtain ⟨k,hk,hmeanK⟩:=dense_group Q (groupKey M b) (degree P report) hQ
    (show 0<(P.card:ℝ) by exact_mod_cast hP) hc hcut hd hmean (by rwa [hK])
  let G:=Q.filter (fun q=>groupKey M b q=k)
  have hGp : 0<G.card := by exact_mod_cast (hcut.trans_le hk)
  obtain ⟨qRef,hRef⟩:=card_pos.mp hGp
  let V:=G.filter (fun q=>c*(P.card:ℝ)≤(degree P report q:ℝ))
  let X:=V.image (point b)
  have hV : c*(G.card:ℝ)≤(V.card:ℝ) :=
    rich_vertices G (degree P report) (by exact_mod_cast hP) hc
      (fun q hq=>hd q (mem_filter.mp hq).1) hmeanK
  have hinj : Function.Injective (point b) := by
    intro x y h
    have he:=congrArg Prod.fst h
    change (x:ℤ)=(y:ℤ) at he
    exact_mod_cast he
  have hcard : X.card=V.card:=card_image_of_injective V hinj
  have hX : X⊆Q.image (point b) := by
    intro x hx
    obtain ⟨q,hq,rfl⟩:=mem_image.mp hx
    exact mem_image_of_mem _ (mem_filter.mp (mem_filter.mp hq).1).1
  refine ⟨qRef,(mem_filter.mp hRef).1,X,hX,?_,?_,?_⟩
  · rw [hcard]
    exact htarget.trans ((mul_le_mul_of_nonneg_left hk hc.le).trans hV)
  · intro x hx y hy he
    obtain ⟨q,hq,rfl⟩:=mem_image.mp hx
    obtain ⟨q',hq',rfl⟩:=mem_image.mp hy
    change (q:ℤ)=(q':ℤ) at he
    have hqq:q=q':=by exact_mod_cast he
    rw [hqq]
  · intro x hx
    obtain ⟨q,hq,rfl⟩:=mem_image.mp hx
    obtain ⟨hG,hdq⟩:=mem_filter.mp hq
    obtain ⟨hQ,hKey⟩:=mem_filter.mp hG
    exact ⟨q,hQ,rfl,hKey.trans (mem_filter.mp hRef).2.symm,hdq⟩

theorem group_congruences (M : ℕ) (b : ℕ→ℤ) (q q' : ℕ) (t : ℕ) (ht : t∣M)
    (he : groupKey M b q=groupKey M b q') :
    (q : ZMod t)=(q':ZMod t) ∧ (b q:ZMod t)=(b q':ZMod t) := by
  have hq : Nat.ModEq M q q' := (ZMod.natCast_eq_natCast_iff _ _ _).mp (congrArg Prod.fst he)
  have hb : Int.ModEq (M:ℤ) (b q) (b q') := (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.snd he)
  exact ⟨(ZMod.natCast_eq_natCast_iff _ _ _).mpr (hq.of_dvd ht),
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hb.of_dvd (by exact_mod_cast ht))⟩

/-- This is the literal (1954) affine decoder, not an abstract label.
For frozen q,b residues and a fixed slope k it is constant in the group. -/
theorem labels_frozen (M : ℕ) (b : ℕ→ℤ) (q q' p k t : ℕ) (a : ℕ→ℤ)
    (ht : t∣M) (he : groupKey M b q=groupKey M b q')
    (hq : (p*q).Coprime t) (hq' : (p*q').Coprime t) :
    literalLabel p q k (b q) a t = literalLabel p q' k (b q') a t := by
  obtain ⟨hQ,hB⟩:=group_congruences M b q q' t ht he
  have heU : natUnit (p*q) t = natUnit (p*q') t := by
    apply Units.ext
    rw [natUnit_coe _ _ hq,natUnit_coe _ _ hq',Nat.cast_mul,Nat.cast_mul,hQ]
  unfold literalLabel
  rw [heU]
  push_cast
  rw [hQ,hB]


def groupScale (w : ℝ) : ℝ := Real.exp (w/(Real.log w)^5)
def groupRichness (w : ℝ) : ℝ := 1/(128*w^66)

/-- Original (1932), (1947) and (1949) imply the two finite scale
budgets, uniformly in the moving modulus and cofactor count. -/
theorem actual_group_scales :
    ∀ᶠ w : ℝ in atTop, ∀ (M : ℕ) (S Qn : ℝ),0<M→0<S→
      Real.log (M:ℝ)≤55*w/(Real.log w)^10 →
      S*Real.exp (-(2323:ℝ)*(Real.log w)^2)≤Qn →
      (M:ℝ)^2*(S/(groupScale w)^3)≤16*groupRichness w*Qn ∧
      S/(groupScale w)^4≤groupRichness w*(S/(groupScale w)^3) := by
  have heg : ∀ᶠ v : ℝ in atTop, (3000:ℝ)*v^7≤Real.exp v := by
    have h := (Real.isLittleO_pow_exp_atTop (n:=7)).bound (by norm_num : (0:ℝ)<1/3000)
    filter_upwards [h,eventually_ge_atTop (0:ℝ)] with v h hv
    simp only [Real.norm_eq_abs,abs_of_nonneg (show 0≤v^7 by positivity),abs_of_pos (Real.exp_pos _)] at h
    linarith
  filter_upwards [Real.tendsto_log_atTop.eventually heg,Real.tendsto_log_atTop.eventually_ge_atTop (100:ℝ),
    eventually_gt_atTop (1:ℝ)] with w he hv hw
  intro M S Qn hM hS hmod hQ
  let v := Real.log w
  let Z := groupScale w
  let c := groupRichness w
  have hw0 : 0<w := zero_lt_one.trans hw
  have hv0 : 0<v := by linarith
  have he' : 3000*v^7≤w := by simpa only [v,Real.exp_log hw0] using he
  have hZ : 0<Z := Real.exp_pos _
  have hZ1 : 1≤Z := Real.one_le_exp (by positivity)
  have hc : 0<c := by dsimp [c,groupRichness]; positivity
  have hv5 : 110≤v^5 := by
    exact (show (110:ℝ)≤100^5 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hv 5)
  have hMZ : (M:ℝ)^2≤Z := by
    apply (Real.log_le_log_iff (by positivity) hZ).mp
    rw [Real.log_pow]
    change (2:ℝ)*Real.log (M:ℝ)≤Real.log Z
    unfold Z groupScale
    rw [Real.log_exp]
    have htmp : 110*w/v^10≤w/v^5 := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have heq : v^10=v^5*v^5 := by ring
      rw [heq]
      have hmul:=mul_le_mul_of_nonneg_right hv5 (show 0≤w*v^5 by positivity)
      nlinarith only [hmul]
    change Real.log (M:ℝ)≤55*w/v^10 at hmod
    change 2*Real.log (M:ℝ)≤w/v^5
    calc
      _ ≤ 2*(55*w/v^10) := mul_le_mul_of_nonneg_left hmod (by norm_num)
      _ = 110*w/v^10 := by ring
      _ ≤ _ := htmp
  have hStrong : 128*w^66*Real.exp (2323*v^2)≤Z := by
    apply (Real.log_le_log_iff (by positivity) hZ).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    change Real.log (128:ℝ)+66*v+2323*v^2≤Real.log Z
    have h128 : Real.log (128:ℝ)≤128 := by linarith [Real.log_le_sub_one_of_pos (show 0<(128:ℝ) by norm_num)]
    have haux : 128+66*v+2323*v^2≤3000*v^2 := by nlinarith only [hv,sq_nonneg (v-100)]
    have hdiv : 3000*v^2≤w/v^5 := by
      apply (le_div_iff₀ (by positivity)).mpr
      simpa only [show v^7=v^2*v^5 by ring,mul_assoc] using he'
    change _≤Real.log (Real.exp (w/v^5))
    rw [Real.log_exp]
    linarith only [h128,haux,hdiv]
  have hZc : 128*w^66≤Z := by
    exact (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))).trans hStrong
  have hinv : 1/Z≤c := by
    unfold c groupRichness
    exact one_div_le_one_div_of_le (by positivity) hZc
  have hQn : 0<Qn := (mul_pos hS (Real.exp_pos _)).trans_le hQ
  have hbudget : (M:ℝ)^2*(S/Z^3)≤16*c*Qn := by
    calc
      _≤Z*(S/Z^3) := mul_le_mul_of_nonneg_right hMZ (by positivity)
      _=S/Z^2 := by field_simp
      _≤S/Z := div_le_div_of_nonneg_left hS.le hZ (le_self_pow₀ hZ1 (by norm_num))
      _≤S/(128*w^66*Real.exp (2323*v^2)) := div_le_div_of_nonneg_left hS.le (by positivity) hStrong
      _=c*(S*Real.exp (-(2323:ℝ)*v^2)) := by
        dsimp [c,groupRichness]
        rw [show -(2323:ℝ)*v^2=-(2323*v^2) by ring,Real.exp_neg]
        ring
      _≤c*Qn := mul_le_mul_of_nonneg_left hQ hc.le
      _≤16*c*Qn := by nlinarith only [mul_nonneg hc.le hQn.le]
  refine ⟨hbudget,?_⟩
  calc
    S/Z^4 = (S/Z^3)*(1/Z) := by field_simp
    _ ≤ (S/Z^3)*c := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = c*(S/Z^3) := mul_comm _ _

/-- Actual CRT group selection with original source numerical scales. -/
theorem actual_group_1953 :
    ∀ᶠ w : ℝ in atTop, ∀ (P Q : Finset ℕ) (M : ℕ) [NeZero M]
      (b : ℕ→ℤ) (report : ℕ→ℕ→Prop) (S : ℝ),0<P.card→0<Q.card→0<S→
      Real.log (M:ℝ)≤55*w/(Real.log w)^10 →
      S*Real.exp (-(2323:ℝ)*(Real.log w)^2)≤(Q.card:ℝ) →
      (P.card:ℝ)*(Q.card:ℝ)/(4*w^66)≤∑q∈Q,(degree P report q:ℝ) →
      ∃ qRef ∈ Q, ∃ X : Finset (ℤ×ℤ),
        X ⊆ Q.image (point b) ∧ S/(groupScale w)^4≤(X.card:ℝ) ∧
        Set.InjOn Prod.fst (X:Set (ℤ×ℤ)) ∧
        ∀x∈X,∃q∈Q,x=point b q ∧ groupKey M b q=groupKey M b qRef ∧
          groupRichness w*(P.card:ℝ)≤(degree P report q:ℝ) := by
  filter_upwards [actual_group_scales,eventually_gt_atTop (1:ℝ)] with w hscale hw
  intro P Q M _ b report S hP hQ hS hmod hcount hmean
  have hw0 := zero_lt_one.trans hw
  obtain ⟨hbudget,htarget⟩:=hscale M S Q.card (Nat.pos_of_ne_zero (NeZero.ne M)) hS hmod hcount
  apply actual_group_rich P Q M b report hP hQ
    (c:=groupRichness w) (cut:=S/(groupScale w)^3)
    (by unfold groupRichness; positivity) (by unfold groupScale; positivity) ?_ hbudget htarget
  calc
    _=(P.card:ℝ)*(Q.card:ℝ)/(4*w^66) := by unfold groupRichness; field_simp; ring
    _≤_:=hmean

variable {I : Type*} [Fintype I] [LinearOrder I]

omit [LinearOrder I] in
theorem decoder_frozen (A : Finset ℕ) (hA : ∀t∈A,t.Prime)
    (v : I→ℕ) (hvP : ∀i,(v i).Prime)
    (M : ℕ) (b : ℕ→ℤ) (q q' p k : ℕ) (a : ℕ→ℤ)
    (hdiv : ∀t∈testPrimes A v,t∣M)
    (he : groupKey M b q=groupKey M b q')
    (hq : ∀t∈testPrimes A v,(p*q).Coprime t)
    (hq' : ∀t∈testPrimes A v,(p*q').Coprime t) :
    literalDecoder A hA v hvP p q k (b q) a =
      literalDecoder A hA v hvP p q' k (b q') a := by
  apply Prod.ext
  · funext t
    apply Fin.ext
    have ht := mem_union_left (univ.image v) t.property
    exact congrArg ZMod.val (labels_frozen M b q q' p k t.val a (hdiv t.val ht) he (hq t.val ht) (hq' t.val ht))
  · funext i
    apply Fin.ext
    have ht := mem_union_right A (mem_image_of_mem v (mem_univ i))
    exact congrArg ZMod.val (labels_frozen M b q q' p k (v i) a (hdiv (v i) ht) he (hq (v i) ht) (hq' (v i) ht))

theorem modulus_divides (A : Finset ℕ) (v : I→ℕ)
    (hinj : Function.Injective v) (hdis : Disjoint A (univ.image v))
    (t : ℕ) (ht : t∈testPrimes A v) :
    t∣(DotJac20261227.Eq1939SourceVariance.pop A v).card := by
  rw [DotJac20261227.DayActualSlopeRarity1955.pop_modulus A v hinj hdis]
  exact dvd_prod_of_mem id ht


end
end DotJac20261227.DayActualCRTGroup1953

