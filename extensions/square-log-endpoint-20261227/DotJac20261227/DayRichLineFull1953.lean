import DotJac20261227.DayMovingLine1953
import DotJac20261227.DayPolynomial1953
import OAI.NumberTheory.Jacobsthal.Estimates.SourceRichSetContradiction

open Real Finset
open OAI.Erdos970
open scoped BigOperators
namespace DotJac20261227.DayRichLineFull1953
open ErdosSourceCollision ErdosLineCollision ErdosRichLine ErdosPrimitiveIntercept
open ErdosInverseAlignment ErdosConvexGraph ErdosInverseStructured ErdosSourcePolynomial
open DotJac20261227.DayMovingLine1953 DotJac20261227.DayPolynomial1953
noncomputable section
open Classical

def richness (w:ℝ):ℝ:=1/(128*w^66)
def threshold (w:ℝ):ℝ:=1/(32768*w^66)

lemma structured_mono (P:Finset ℕ) (a:ℕ → ℤ) {S R Z c d:ℝ}
    (hS:0 ≤ S) (hR:0 ≤ R) (hcd:c ≤ d) {p q:ℕ}
    (h:Structured P a S R Z d p q):Structured P a S R Z c p q:=by
  obtain ⟨t,ht,ha,hb⟩:=h
  refine ⟨t,(mem_sourceRationalList P a hS hR t).mpr ?_,ha,hb⟩
  obtain ⟨hnum,hden,hn⟩:=(mem_sourceRationalList P a hS hR t).mp ht
  exact ⟨hnum,hden,(mul_le_mul_of_nonneg_right hcd (Nat.cast_nonneg _)).trans hn⟩

lemma rich_threshold {w:ℝ} (hw:0<w):threshold w ≤ richness w/4:=by
  unfold threshold richness
  have h:0<w^66:=pow_pos hw _
  field_simp [h.ne']
  linarith

lemma rich_cost {w R:ℝ} (hw:1000 ≤ w) (hR:0<R)
    (P:Finset ℕ) (T:ℕ → Finset ℤ)
    (hcard:(P.card:ℝ) ≤ R/w^19)
    (hp:∀p∈P,(p:ℝ)≤2*R ∧ 0≤log (p:ℝ) ∧ log (p:ℝ)≤2*w)
    (hT:∀p∈P,((T p).card:ℝ)≤(p:ℝ)/w^410):
    (∑p:P,((T p.val).card:ℝ)*log (p.val:ℝ))≤4*R^2/w^420:=by
  have hw0:0<w:=by linarith
  have hw1:1≤w:=by linarith
  rw [Finset.sum_coe_sort P (fun p:ℕ=>((T p).card:ℝ)*log (p:ℝ))]
  calc
    _≤∑p∈P,(2*R/w^410)*(2*w):=by
      apply sum_le_sum
      intro p hp'
      exact mul_le_mul ((hT p hp').trans (div_le_div_of_nonneg_right (hp p hp').1 (by positivity))) (hp p hp').2.2 (hp p hp').2.1 (by positivity)
    _=(P.card:ℝ)*((2*R/w^410)*(2*w)):=by simp
    _≤(R/w^19)*((2*R/w^410)*(2*w)):=mul_le_mul_of_nonneg_right hcard (by positivity)
    _=4*R^2/w^428:=by
      rw [show w^428=w^19*w^409 by rw [←pow_add]]
      rw [show w^410=w^409*w by rw [←pow_succ]]
      field_simp [hw0.ne']
      ring
    _≤4*R^2/w^420:=div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hw1 (by norm_num))

lemma rich_log_mass {w R:ℝ} (hw:1000≤w) (hR:0<R)
    (P I:Finset ℕ) (hI:I⊆P)
    (hP:R/w^22≤(P.card:ℝ)) (hlog:128≤log R)
    (hp:∀p∈P,R≤(p:ℝ)) (hRich:richness w*(P.card:ℝ)≤(I.card:ℝ)):
    R/w^88≤∑p∈I,log (p:ℝ):=by
  have hw0:0<w:=by linarith
  calc
    _=(richness w*(R/w^22))*128:=by unfold richness;rw [show w^88=w^66*w^22 by rw [←pow_add]];field_simp [hw0.ne']
    _≤(richness w*(P.card:ℝ))*128:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by unfold richness;positivity)) (by norm_num)
    _≤(I.card:ℝ)*128:=mul_le_mul_of_nonneg_right hRich (by norm_num)
    _=∑p∈I,(128:ℝ):=by simp
    _≤_:=sum_le_sum fun p hp'=>hlog.trans (log_le_log hR (hp p (hI hp')))

lemma ignored_small {w R n N:ℝ} (hw:1000≤w)
    (hR:w^200≤R) (hn:R/w^23≤n) (hN:0≤N):
    w^4*N ≤ n*N/(512*w^66):=by
  have hw0:0<w:=by linarith
  have hw1:1≤w:=by linarith
  have hsmall:512*w^93≤ w^200:=by
    calc
      _≤w^2*w^93:=by gcongr; nlinarith only [hw]
      _=w^95:=by rw [←pow_add]
      _≤_:=pow_le_pow_right₀ hw1 (by norm_num)
  have hn':(512*w^66)*w^4≤ n:=by
    apply le_trans _ hn
    apply (le_div_iff₀ (pow_pos hw0 23)).mpr
    calc
      _=512*w^93:=by ring
      _≤w^200:=hsmall
      _≤R:=hR
  apply (le_div_iff₀ (by positivity :0<512*w^66)).mpr
  calc
    _=((512*w^66)*w^4)*N:=by ring
    _≤_:=mul_le_mul_of_nonneg_right hn' hN

/-- True moving nonstructured richness is impossible under the explicit
thin-bin source geometry. This is a finite polynomial/line incidence
connector, not an application of the old fixed-parameter asymptotic
rich-line theorem. -/
theorem actual_no_rich_nonstructured {w R S Z α:ℝ}
    (hw:1000≤w) (hw2:2000≤w)
    (hRlo:w^200≤R) (hRhi:R≤exp (w/100))
    (hSlo:exp ((19/10:ℝ)*w)≤S) (hShi:S≤exp ((21/10:ℝ)*w))
    (hZ:0<Z) (hZ2:2≤Z^2) (hZ4:Z^4≤exp (w/100))
    (hα:0<α) (hαlo:3/α≤w^4)
    (P:Finset ℕ) (hP:∀p∈P,p.Prime)
    (hPlarge:∀p∈P,(exp w)^α≤(p:ℝ))
    (hpR:∀p∈P,R≤(p:ℝ) ∧ (p:ℝ)≤2*R ∧ 0≤log (p:ℝ) ∧ log (p:ℝ)≤2*w)
    (hlog:128≤log R) (hnlo:R/w^22≤(P.card:ℝ)) (hnhi:(P.card:ℝ)≤R/w^19)
    (a:ℕ → ℤ) (T:ℕ → Finset ℤ) (hT:∀p∈P,((T p).card:ℝ)≤(p:ℝ)/w^410)
    (X:Finset (ℤ×ℤ)) (hbox:∀x∈X,InSquare S x)
    (hinj:Set.InjOn Prod.fst (X:Set (ℤ×ℤ))) (hX:S/Z^4≤(X.card:ℝ))
    (hclass:∀v∈X,∀ell∈v.1.toNat.primeFactors,(v.2:ZMod ell)=(a ell:ZMod ell))
    (hrich:∀v∈X,richness w*(P.card:ℝ)≤((nonstructuredPrimes P a T S R Z (threshold w) v).card:ℝ)):False:=by
  have hw0:0<w:=by linarith
  have hw1:1≤w:=by linarith
  have hR:0<R:=(pow_pos hw0 _).trans_le hRlo
  have hS:0<S:=(exp_pos _).trans_le hSlo
  have hZ1:1≤Z:=by nlinarith only [hZ2,hZ]
  have hRich:0<richness w:=by unfold richness;positivity
  have hp0:0<(P.card:ℝ):=(div_pos hR (pow_pos hw0 _)).trans_le hnlo
  have hPpos:0<P.card:=by exact_mod_cast hp0
  have hnlo':R/w^23≤(P.card:ℝ):=(div_le_div_of_nonneg_left hR.le (by positivity) (pow_le_pow_right₀ hw1 (by norm_num))).trans hnlo
  have hShi':S≤exp (3*w):=hShi.trans (exp_le_exp.mpr (by linarith))
  have hRhi':R≤exp w:=hRhi.trans (exp_le_exp.mpr (by linarith))
  obtain ⟨Q,hQ,hdeg,hzero⟩:=actual_degree_polynomial P hP (fun p=>T p.val) (fun p=>a p.val) (show 4≤w by linarith) hRlo hRhi' hShi'
    (rich_cost hw hR P T hnhi (fun p hp=>(hpR p hp).2) hT)
  have hzeros:∀v∈X,MvPolynomial.eval ![v.1,v.2] Q=0:=by
    intro v hv
    let I:=nonstructuredPrimes P a T S R Z (threshold w) v
    have hIP:I⊆P:=filter_subset _ _
    exact hzero v.1 v.2 (hbox v hv).1 (hbox v hv).2 I hIP
      (fun p=>(mem_filter.mp p.property).2.1)
      (rich_log_mass hw hR P I hIP hnlo hlog (fun p hp=>(hpR p hp).1) (hrich v hv))
  have hD:(⌊R/w^150⌋₊:ℝ)≤R:= (Nat.floor_le (by positivity)).trans
    (div_le_self hR.le (one_le_pow₀ hw1))
  obtain ⟨l,Y,hYX,hY,hline,hd,_,hb⟩:=actual_integer_line Q hQ ⌊R/w^150⌋₊ hdeg hw2 hR hD hRhi hSlo hShi hZ hZ2 hZ4 X hbox hzeros hinj hX
  have hYpos:0<(Y.card:ℝ):=(div_pos hS (mul_pos hR (pow_pos hZ _))).trans hY
  have hYpos':0<Y.card:=by exact_mod_cast hYpos
  have hZ6:Z^6≤exp (w/50):=by
    calc
      _≤Z^8:=pow_le_pow_right₀ hZ1 (by norm_num)
      _=(Z^4)^2:=by ring
      _≤(exp (w/100))^2:=pow_le_pow_left₀ (by positivity) hZ4 _
      _=_:=by rw [←exp_nat_mul];congr 1;push_cast;ring
  have hYbig:R≤(Y.card:ℝ):=by
    apply le_trans _ hY.le
    apply (le_div_iff₀ (mul_pos hR (pow_pos hZ _))).mpr
    calc
      _=R^2*Z^6:=by ring
      _≤(exp (w/100))^2*exp (w/50):=by gcongr
      _=exp (w/25):=by rw [←exp_nat_mul,←exp_add];congr 1;push_cast;ring
      _≤exp ((19/10:ℝ)*w):=exp_le_exp.mpr (by linarith)
      _≤S:=hSlo
  have hZ10:Z^10≤exp (3*w/100):=by
    calc
      _≤Z^12:=pow_le_pow_right₀ hZ1 (by norm_num)
      _=(Z^4)^3:=by ring
      _≤(exp (w/100))^3:=pow_le_pow_left₀ (by positivity) hZ4 _
      _=_:=by rw [←exp_nat_mul];congr 1;push_cast;ring
  have hdexp:(l.denominator:ℝ)≤exp w:=by
    calc
      _≤R*Z^10:=hd
      _≤exp (w/100)*exp (3*w/100):=by gcongr
      _≤exp w:=by rw [←exp_add];exact exp_le_exp.mpr (by linarith)
  obtain ⟨r⟩:=exists_intercept_reduction l
  let U:=unalignedPrimes P a r
  let N:ℝ:=Y.card
  let n:ℝ:=P.card
  let L:ℝ:=∑p∈U,((incidentPoints Y (a p) p (T p)).card:ℝ)
  have hU:U⊆P:=filter_subset _ _
  have hYbox:∀v∈Y,InSquare S v:=fun v hv=>hbox v (hYX hv)
  have hYinj:Set.InjOn Prod.fst (Y:Set (ℤ×ℤ)):=fun v hv u hu h=>hinj (hYX hv) (hYX hu) h
  have hexp:1<exp w:=one_lt_exp_iff.mpr hw0
  have hSexp:S≤(exp w)^3:=by rw [←exp_nat_mul]; simpa [mul_comm] using hShi'
  have hcol:=actual_collision_bound r U Y a T hline (fun p hp=>hP p (hU hp))
    (fun p hp=>(mem_filter.mp hp).2.1) (fun p hp=>(mem_filter.mp hp).2.2)
    hYinj S (exp w) α hYbox hexp hα (fun p hp=>hPlarge p (hU hp)) hSexp
  have hL:0≤L:=sum_nonneg (fun p _=>Nat.cast_nonneg _)
  have hK:(∑p∈U,((T p).card:ℝ))≤2*n*R/w^400:=by
    calc
      _≤∑p∈P,((T p).card:ℝ):=sum_le_sum_of_subset_of_nonneg hU (fun _ _ _=>Nat.cast_nonneg _)
      _≤∑p∈P,2*R/w^410:=sum_le_sum fun p hp=>(hT p hp).trans (div_le_div_of_nonneg_right (hpR p hp).2.1 (by positivity))
      _=n*(2*R/w^410):=by simp [n]
      _=2*n*R/w^410:=by ring
      _≤2*n*R/w^400:=div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hw1 (by norm_num))
  have hLcap:L≤n*N:=(total_incidence_le_product U Y a T).trans
    (mul_le_mul_of_nonneg_right (by change (U.card:ℝ)≤(P.card:ℝ);exact_mod_cast card_le_card hU) (Nat.cast_nonneg _))
  have hcol':L^2≤(2*n*R/w^400)*(w^4*N^2+L):=by
    exact hcol.trans (mul_le_mul hK (add_le_add (mul_le_mul_of_nonneg_right hαlo (sq_nonneg N)) le_rfl)
      (by positivity) (by positivity))
  have hwrong:=moving_collision_scalar hw hR hp0 hYpos hL hnlo' hYbig hLcap hcol'
  let V:=ignoredPrimes P l.denominator
  have hV:=ignoredPrimes_card_le P l.denominator l.denominator_pos hP (exp w) α hexp hα hPlarge hdexp
  have hV':(V.card:ℝ)≤w^4:=hV.trans ((div_le_div_of_nonneg_right (by norm_num : (1:ℝ)≤3) hα.le).trans hαlo)
  have hignored:(∑p∈V,((incidentPoints Y (a p) p (T p)).card:ℝ))≤n*N/(512*w^66):=
    (total_incidence_le_product V Y a T).trans
      ((mul_le_mul_of_nonneg_right hV' (Nat.cast_nonneg _)).trans (ignored_small hw hRlo hnlo' (Nat.cast_nonneg _)))
  have hbad:L+(∑p∈V,((incidentPoints Y (a p) p (T p)).card:ℝ))≤(richness w/2)*n*N:=by
    calc
      _≤n*N/(512*w^66)+n*N/(512*w^66):=add_le_add hwrong hignored
      _=(richness w/2)*n*N:=by unfold richness;ring
  have hrich':∀v∈Y,richness w*(P.card:ℝ)≤((nonstructuredPrimes P a T S R Z (richness w/4) v).card:ℝ):=by
    intro v hv
    apply (hrich v (hYX hv)).trans
    exact_mod_cast card_le_card (show nonstructuredPrimes P a T S R Z (threshold w) v ⊆ nonstructuredPrimes P a T S R Z (richness w/4) v by
      intro p hp
      obtain ⟨hpP,hi,hn⟩:=mem_filter.mp hp
      exact mem_filter.mpr ⟨hpP,hi,fun hs=>hn (structured_mono P a hS.le hR.le (rich_threshold hw0) hs)⟩)
  exact no_rich_nonstructured_line r P Y a T S R Z (richness w) hRich hPpos hYpos' hS.le hR.le hline hYbox
    (fun v hv=>hclass v (hYX hv)) hd hb hrich' hbad

#print axioms structured_mono
#print axioms rich_threshold
#print axioms rich_cost
#print axioms rich_log_mass
#print axioms ignored_small
#print axioms actual_no_rich_nonstructured
end
end DotJac20261227.DayRichLineFull1953