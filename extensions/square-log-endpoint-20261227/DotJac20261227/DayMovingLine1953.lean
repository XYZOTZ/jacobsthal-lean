import DotJac20261227.DayRichFactor1953
import OAI.NumberTheory.Jacobsthal.Sieve.IntegerRichLine
import OAI.NumberTheory.Jacobsthal.Estimates.ActualCollisionBound

open Real Finset
open OAI.Erdos970
open scoped BigOperators
namespace DotJac20261227.DayMovingLine1953
open DotJac20261227.DayRichFactor1953
open ErdosRichLine ErdosComplexCurveFactors ErdosCriticalGeometry ErdosConvexGraph
open ErdosPrimitiveIntercept
noncomputable section
open Classical

/-- Complete literal moving integer line extraction from the already
validated moving polynomial zero set. This does not apply a fixed-alpha
asymptotic rich-line theorem. -/
theorem actual_integer_line
    (Q : MvPolynomial (Fin 2) ℤ) (hQ:Q≠0) (D:ℕ) (hdeg:Q.totalDegree ≤  D)
    {w R S Z:ℝ} (hw:2000≤ w) (hR:0< R) (hRD:(D:ℝ)≤ R)
    (hRu:R ≤  exp (w/100)) (hSlo:exp ((19/10:ℝ)*w)≤ S)
    (hShi:S ≤  exp ((21/10:ℝ)*w)) (hZ:0< Z)
    (hZ2:2≤ Z^2) (hZ4:Z^4≤ exp (w/100))
    (X:Finset (ℤ×ℤ)) (hbox:∀x∈X,InSquare S x)
    (hzero:∀x∈X,MvPolynomial.eval ![x.1,x.2] Q=0)
    (hinj:Set.InjOn Prod.fst (X:Set (ℤ×ℤ))) (hXlarge:S/Z^4≤(X.card:ℝ)) :
    ∃ (l:PrimitiveIntegerLine) (Y:Finset (ℤ×ℤ)),
      Y⊆X ∧ S/(R*Z^6)<(Y.card:ℝ) ∧ (∀r∈Y,l.Contains r) ∧
      (l.denominator:ℝ)≤ R*Z^10 ∧ |(l.slope:ℝ)|≤ R*Z^10 ∧
      |(l.intercept:ℝ)|≤ S*R*Z^10 := by
  have hQ' : integerComplexification Q≠0 := by
    intro h
    apply hQ
    exact MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
      (by simpa only [integerComplexification,map_zero] using h)
  have hD' : (integerComplexification Q).totalDegree ≤  D:=by rwa [integerComplexification_degree]
  have hX:X⊆complexSquarePoints (integerComplexification Q) S:=by
    intro p hp
    apply (mem_complexSquarePoints _ S p).mpr
    refine ⟨hbox p hp,?_⟩
    rw [integerComplexification_eval,hzero p hp,Int.cast_zero]
  obtain ⟨F,hF,hFdiv,hFd,hcount⟩:=actual_rich_factor (integerComplexification Q)
    hQ' D hD' hw hR hRD hRu hSlo hShi hZ hZ2 hZ4 X hX hXlarge
  let Y:=X∩complexSquarePoints F S
  have hY:Y⊆X:=inter_subset_left
  have hS0:0< S:=(exp_pos _).trans_le hSlo
  have hZ1:1≤ Z:=by nlinarith only [hZ2,hZ]
  have hZ6:Z^6≤ exp (w/50):=by
    calc
      _≤ Z^8:=pow_le_pow_right₀ hZ1 (by norm_num)
      _=(Z^4)^2:=by ring
      _≤(exp (w/100))^2:=pow_le_pow_left₀ (by positivity) hZ4 2
      _=_:=by rw [←exp_nat_mul];congr 1;push_cast;ring
  have hM:1≤ S/(R*Z^6):=by
    apply (le_div_iff₀ (mul_pos hR (pow_pos hZ _))).mpr
    rw [one_mul]
    calc
      _≤ exp (w/100)*exp (w/50):=mul_le_mul hRu hZ6 (by positivity) (by positivity)
      _=exp ((3/100:ℝ)*w):=by rw [←exp_add];congr 1;ring
      _≤ exp ((19/10:ℝ)*w):=exp_le_exp.mpr (by linarith only [hw])
      _≤ S:=hSlo
  have htwo:1< Y.card:=by exact_mod_cast (lt_of_le_of_lt hM hcount)
  obtain ⟨p,hp,q,hq,hneq⟩:=Finset.one_lt_card.mp htwo
  have hp1:p.1≠q.1:=fun he=>hneq (hinj (hY hp) (hY hq) he)
  have hpz:=((mem_complexSquarePoints F S p).mp (mem_inter.mp hp).2).2
  have hqz:=((mem_complexSquarePoints F S q).mp (mem_inter.mp hq).2).2
  obtain ⟨l,hl⟩:=primitive_line_of_polynomial F hFd p q hp1 hpz hqz
  have hline:∀r∈Y,l.Contains r:=fun r hr=>hl r
    (((mem_complexSquarePoints F S r).mp (mem_inter.mp hr).2).2)
  have hyinj:Set.InjOn Prod.fst (Y:Set (ℤ×ℤ)):=fun _ hp _ hq he=>
    hinj (hY hp) (hY hq) he
  obtain ⟨hd,ha,hb⟩:=l.height_bounds Y S hS0.le (by omega)
    hyinj (fun r hr=>hbox r (hY hr)) hline
  have hN:0<(Y.card:ℝ):=by exact_mod_cast (Nat.zero_lt_of_lt htwo)
  have hsize:S/(R*Z^6)<(Y.card:ℝ):=hcount
  have hSdiv:S/(Y.card:ℝ)≤ R*Z^6:=by
    apply (div_le_iff₀ hN).mpr
    exact (le_of_lt ((div_lt_iff₀ (mul_pos hR (pow_pos hZ _))).mp hsize)).trans_eq (by ring)
  have hZpow:4≤ Z^4:=by
    rw [show Z^4=(Z^2)^2 by ring]
    calc
      (4:ℝ)=(2:ℝ)^2:=by norm_num
      _≤ _:=pow_le_pow_left₀ (by norm_num) hZ2 2
  have hslack:4*(R*Z^6)≤ R*Z^10:=by
    rw [show R*Z^10=R*Z^6*Z^4 by ring]
    nlinarith only [mul_le_mul_of_nonneg_left hZpow (show 0≤ R*Z^6 by positivity)]
  have hsmall:2*(R*Z^6)≤ R*Z^10:=by
    nlinarith only [hslack,show 0≤ R*Z^6 by positivity]
  refine ⟨l,Y,hY,hcount,hline,?_,?_,?_⟩
  · calc
      _≤2*S/Y.card:=hd
      _=2*(S/Y.card):=by ring
      _≤2*(R*Z^6):=mul_le_mul_of_nonneg_left hSdiv (by norm_num)
      _≤ _:=hsmall
  · calc
      _≤2*S/Y.card:=ha
      _=2*(S/Y.card):=by ring
      _≤2*(R*Z^6):=mul_le_mul_of_nonneg_left hSdiv (by norm_num)
      _≤ _:=hsmall
  · calc
      _≤4*S^2/Y.card:=hb
      _=S*(4*(S/Y.card)):=by ring
      _≤ S*(4*(R*Z^6)):=by gcongr
      _≤ S*(R*Z^10):=mul_le_mul_of_nonneg_left hslack hS0.le
      _=_:=by ring

/-- Exact numerical normalization of the moving wrong-incidence bound.
All heights and collision counts are actual quantities; no fixed positive
alpha, fixed-width eta or fixed abundance c are assumed. -/
theorem moving_collision_scalar {w R n N L:ℝ} (hw:1000≤ w)
    (_hR:0< R) (hn:0< n) (hN:0< N) (hL:0≤ L)
    (hcount:R/w^23≤ n) (hNbig:R ≤  N) (hcap:L ≤  n*N)
    (hcollision:L^2≤(2*n*R/w^400)*(w^4*N^2+L)) :
    L ≤  n*N/(512*w^66) := by
  have hw0:0< w:=by linarith
  have hw1:1≤ w:=by linarith
  have hR' : R ≤  n*w^23:=(div_le_iff₀ (pow_pos hw0 _)).mp hcount
  have h1 : (2*n*R/w^400)*(w^4*N^2)≤2*(n*N)^2/w^373:=by
    calc
      _≤(2*n*(n*w^23)/w^400)*(w^4*N^2):=by gcongr
      _=_:=by
        rw [show w^400=w^23*w^4*w^373 by ring]
        field_simp [hw0.ne']
  have h2 : (2*n*R/w^400)*L ≤ 2*(n*N)^2/w^400:=by
    calc
      _≤(2*n*N/w^400)*(n*N):=by gcongr
      _=_:=by ring
  have h2' : 2*(n*N)^2/w^400≤2*(n*N)^2/w^373:=
    div_le_div_of_nonneg_left (by positivity) (pow_pos hw0 _) (pow_le_pow_right₀ hw1 (by norm_num))
  have hL2:L^2≤4*(n*N)^2/w^373:=by
    rw [mul_add] at hcollision
    calc
      _≤_:=hcollision
      _≤_:=add_le_add h1 (h2.trans h2')
      _=_:=by ring
  have hlarge:(4:ℝ)*512^2≤ w^241:=by
    calc
      _≤(1000:ℝ)^3:=by norm_num
      _≤ w^3:=pow_le_pow_left₀ (by norm_num) hw _
      _≤ w^241:=pow_le_pow_right₀ hw1 (by norm_num)
  have htarget : 4*(n*N)^2/w^373≤(n*N/(512*w^66))^2:=by
    rw [div_pow,show (512*w^66)^2=(512:ℝ)^2*w^132 by ring]
    apply (div_le_div_iff₀ (pow_pos hw0 _) (show 0<(512:ℝ)^2*w^132 by positivity)).mpr
    rw [show w^373=w^241*w^132 by rw [←pow_add]]
    nlinarith only [mul_le_mul_of_nonneg_right hlarge
      (show 0≤(n*N)^2*w^132 by positivity)]
  have hss:=hL2.trans htarget
  exact (sq_le_sq₀ hL (by positivity)).mp hss

#print axioms actual_integer_line
#print axioms moving_collision_scalar
end
end DotJac20261227.DayMovingLine1953


