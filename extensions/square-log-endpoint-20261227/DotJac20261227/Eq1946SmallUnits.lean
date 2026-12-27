import DotJac20261227.Eq1946SmallPushforward

/-! Literal unit families in (1959) for a signed integer interval.
No assumption about a model of actual prime p is used. On each relevant
prime the lifts are defined by genuine coprimality, and their actual
residues follow from pm=C0+Hk0. Off the relevant coordinates the
families may be set to one without affecting any test. -/
namespace DotJac20261227.Eq1946SmallUnits
open scoped Classical BigOperators
open DotJac20261227.Eq1946SmallPushforward
noncomputable section

def signedUnit (t : ℕ) (x : ℤ) (hc : x.natAbs.Coprime t) : (ZMod t)ˣ :=
  ZMod.unitOfIsCoprime x (Int.isCoprime_iff_gcd_eq_one.mpr
    (by simpa only [Int.gcd_def,Int.natAbs_natCast] using hc.gcd_eq_one))

theorem signedUnit_coe (t : ℕ) (x : ℤ) (hc : x.natAbs.Coprime t) :
    (signedUnit t x hc:ZMod t)=(x:ZMod t) := by
  simp only [signedUnit,ZMod.coe_unitOfIsCoprime]

def natUnit (x t : ℕ) : (ZMod t)ˣ :=
  if hc : x.Coprime t then ZMod.unitOfCoprime x hc else 1

theorem natUnit_coe (x t : ℕ) (hc : x.Coprime t) :
    (natUnit x t:ZMod t)=(x:ZMod t) := by
  simp only [natUnit,dite_eq_left hc,ZMod.coe_unitOfCoprime]

theorem signedC0_coprime (C0 : ℤ) (H : ℕ) (hc : Int.gcd C0 (H:ℤ)=1) :
    C0.natAbs.Coprime H := by
  rw [Nat.coprime_iff_gcd_eq_one]
  simpa only [Int.gcd_def,Int.natAbs_natCast] using hc

def conditionalP0 (H : ℕ) (C0 : ℤ) (hC0 : C0.natAbs.Coprime H)
    (M : ℤ) (n t : ℕ) : (ZMod t)ˣ :=
  if hc : t∣H ∧ (M+(n:ℤ)).natAbs.Coprime H then
    signedUnit t C0 (hC0.of_dvd_right hc.1)*
       (signedUnit t (M+(n:ℤ)) (hc.2.of_dvd_right hc.1))⁻¹
  else 1

/-- Given the true m (hence coprime H), p mod every t|H is already
determined by C0 and m, independent of the k0 coordinate. -/
theorem conditionalP0_coe (H : ℕ) (C0 : ℤ) (hC0 : C0.natAbs.Coprime H)
    (M : ℤ) (n t p k : ℕ) (ht : t∣H) (hm : (M+(n:ℤ)).natAbs.Coprime H)
    (heq : (p:ℤ)*(M+(n:ℤ))=C0+(H:ℤ)*(k:ℤ)) :
    (conditionalP0 H C0 hC0 M n t:ZMod t)=(p:ZMod t) := by
  have hHt : (H:ZMod t)=0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (H:ℤ) t).mpr (by exact_mod_cast ht)
    simpa only [Int.cast_natCast] using h
  have he := congrArg (fun x:ℤ=>(x:ZMod t)) heq
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_add,hHt,zero_mul,add_zero] at he
  let m := M+(n:ℤ)
  let invm := signedUnit t m (hm.of_dvd_right ht)
  have hunit : (invm:ZMod t)=(m:ZMod t) := signedUnit_coe _ _ _
  have hinv : ((m:ZMod t))*(↑(invm⁻¹):ZMod t)=1 := by
    rw [←hunit,Units.mul_inv]
  have he' : (p:ZMod t)*(m:ZMod t)=(C0:ZMod t) := by
    simpa only [m,Int.cast_add,Int.cast_natCast] using he
  have hmul := congrArg (fun z:ZMod t=>z*(↑(invm⁻¹):ZMod t)) he'
  simp only [mul_assoc,hinv,mul_one] at hmul
  rw [conditionalP0,dite_eq_left ⟨ht,hm⟩,Units.val_mul,signedUnit_coe]
  exact hmul.symm

def projectionUnit (T1 : ℕ) [NeZero T1] (a : (ZMod T1)ˣ) (t : ℕ) : (ZMod t)ˣ :=
  if ht : t∣T1 then ZMod.unitOfCoprime a.val.val ((ZMod.val_coe_unit_coprime a).of_dvd_right ht)
  else 1

/-- Exact reduction of a genuine p-unit modulo the selected T1. -/
theorem projectionUnit_coe (T1 : ℕ) [NeZero T1] (a : (ZMod T1)ˣ) (p t : ℕ)
    (ht : t∣T1) (hp : (p:ZMod T1)=(a:ZMod T1)) :
    (projectionUnit T1 a t:ZMod t)=(p:ZMod t) := by
  have h : Nat.ModEq T1 p a.val.val := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [ZMod.natCast_zmod_val]
    exact hp
  have ht' : Nat.ModEq t p a.val.val := h.of_dvd ht
  rw [projectionUnit,dite_eq_left ht,ZMod.coe_unitOfCoprime]
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr ht').symm

/-- Complete k0-period representative yields the actual k0 class at
each t|T0, not a separate independent residue. -/
theorem k_representative_coe (T0 : ℕ) [NeZero T0] (k t : ℕ) (ht : t∣T0) :
    (((k:ZMod T0).val:ℕ):ZMod t)=(k:ZMod t) := by
  have h : Nat.ModEq T0 (k:ZMod T0).val k := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [ZMod.natCast_zmod_val]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h.of_dvd ht)

def canonicalU1 (T1 qA : ℕ) [NeZero T1] (a : (ZMod T1)ˣ) (t : ℕ) : (ZMod t)ˣ :=
  projectionUnit T1 a t*natUnit qA t

def canonicalH1 (H t : ℕ) : (ZMod t)ˣ := natUnit H t

theorem canonicalU1_coe (T1 qA : ℕ) [NeZero T1] (a : (ZMod T1)ˣ) (p t : ℕ)
    (ht : t∣T1) (hp : (p:ZMod T1)=(a:ZMod T1)) (hqA : qA.Coprime t) :
    (canonicalU1 T1 qA a t:ZMod t)=(p:ZMod t)*(qA:ZMod t) := by
  simp only [canonicalU1,Units.val_mul,projectionUnit_coe T1 a p t ht hp,natUnit_coe qA t hqA]

def canonicalBeta0 (q : ℕ) (b : ℤ) (a : ℕ→ℤ) (t : ℕ) : ZMod t :=
  ((a t-b:ℤ):ZMod t)*(↑((natUnit q t)⁻¹):ZMod t)

def canonicalBeta1 (Dstar : ℕ) (Astar : ℤ) (a : ℕ→ℤ) (t : ℕ) : ZMod t :=
  (((Dstar:ℤ)*a t-Astar:ℤ):ZMod t)

/-- Small-H first row (t|H): literal original integer n=b+q(k+pj)
hits a_t iff the correctly shifted test position j is the decoded label.
This uses q coprime t, not just q_A coprime H. -/
theorem first_test_actual (H T0 q : ℕ) [NeZero T0] (C0 : ℤ)
    (hC0 : C0.natAbs.Coprime H) (M b : ℤ) (a : ℕ→ℤ)
    (n t p k : ℕ) (j : ℤ) (htH : t∣H) (ht0 : t∣T0)
    (hm : (M+(n:ℤ)).natAbs.Coprime H) (hq : q.Coprime t)
    (heq : (p:ℤ)*(M+(n:ℤ))=C0+(H:ℤ)*(k:ℤ)) :
    (j:ZMod t)=label0 (canonicalBeta0 q b a t)
        (conditionalP0 H C0 hC0 M n t) (k:ZMod T0).val ↔
      ((b+(q:ℤ)*((k:ℤ)+(p:ℤ)*j):ℤ):ZMod t)=(a t:ZMod t) := by
  rw [label0_eq,conditionalP0_coe H C0 hC0 M n t p k htH hm heq,
    k_representative_coe T0 k t ht0]
  unfold canonicalBeta0
  push_cast
  let u := natUnit q t
  have hu : (u:ZMod t)=(q:ZMod t) := natUnit_coe q t hq
  have hinv : (↑(u⁻¹):ZMod t)*(q:ZMod t)=1 := by rw [←hu,Units.inv_mul]
  have hInv' : (q:ZMod t)*(↑(u⁻¹):ZMod t)=1 := by rw [←hu,Units.mul_inv]
  change (k:ZMod t)+(p:ZMod t)*(j:ZMod t)=
      ((a t:ZMod t)-(b:ZMod t))*(↑(u⁻¹):ZMod t) ↔ _
  constructor
  · intro he
    rw [he,mul_left_comm, hInv',mul_one]
    ring
  · intro he
    have he' : (q:ZMod t)*((k:ZMod t)+(p:ZMod t)*(j:ZMod t))=
        (a t:ZMod t)-(b:ZMod t) := by linear_combination he
    have hmul := congrArg (fun z:ZMod t=>(↑(u⁻¹):ZMod t)*z) he'
    simp only [←mul_assoc,hinv,one_mul] at hmul
    simpa only [mul_comm (↑(u⁻¹):ZMod t)] using hmul

/-- Exact affine identity at every tested j. No division of integers
is carried out in this identity: the rational-source relations are the
integer defining equalities q=q_A q_E, H=D_* q_E,
C0 q_A=D_* b_q-A_* and pm=C0+Hk. -/
theorem scaled_integer_identity (H q qA qE Dstar p k : ℕ) (C0 Astar b m j : ℤ)
    (hq : q=qA*qE) (hH : H=Dstar*qE) (hC : C0*(qA:ℤ)=(Dstar:ℤ)*b-Astar)
    (hpm : (p:ℤ)*m=C0+(H:ℤ)*(k:ℤ)) :
    (Dstar:ℤ)*(b+(q:ℤ)*((k:ℤ)+(p:ℤ)*j))-Astar =
      (p:ℤ)*(qA:ℤ)*(m+(H:ℤ)*j) := by
  have he : (p:ℤ)*(qA:ℤ)*m=(qA:ℤ)*(C0+(H:ℤ)*(k:ℤ)) := by
    calc
      _ = (qA:ℤ)*((p:ℤ)*m) := by ring
      _ = _ := by rw [hpm]
  have heC : (qA:ℤ)*C0=(Dstar:ℤ)*b-Astar := by rw [mul_comm,hC]
  rw [hq,hH] at *
  push_cast at *
  linear_combination -heC-he

/-- The second (t∤H) literal (1959) row. D_* is a unit since it
divides H and t is prime not dividing H. The equality to the original
coordinate uses this fact, not an independence assertion. -/
theorem second_test_actual (H T1 q qA qE Dstar : ℕ) [NeZero T1]
    (C0 Astar M b : ℤ) (a : ℕ→ℤ) (punit : (ZMod T1)ˣ)
    (n t p k : ℕ) (j : ℤ) (ht1 : t∣T1)
    (hp : (p:ZMod T1)=(punit:ZMod T1)) (hqA : qA.Coprime t)
    (hHt : H.Coprime t) (hD : Dstar.Coprime t)
    (hq : q=qA*qE) (hH : H=Dstar*qE) (hC : C0*(qA:ℤ)=(Dstar:ℤ)*b-Astar)
    (hpm : (p:ℤ)*(M+(n:ℤ))=C0+(H:ℤ)*(k:ℤ)) :
    (j:ZMod t)=label1 (M:ZMod t) (canonicalBeta1 Dstar Astar a t)
      (canonicalU1 T1 qA punit t) (canonicalH1 H t) n ↔
      ((b+(q:ℤ)*((k:ℤ)+(p:ℤ)*j):ℤ):ZMod t)=(a t:ZMod t) := by
  rw [label1_eq,canonicalU1_coe T1 qA punit p t ht1 hp hqA]
  rw [show (canonicalH1 H t:ZMod t)=(H:ZMod t) from natUnit_coe H t hHt]
  have hident := congrArg (fun x:ℤ=>(x:ZMod t))
    (scaled_integer_identity H q qA qE Dstar p k C0 Astar b (M+(n:ℤ)) j hq hH hC hpm)
  push_cast at hident
  rw [←hident]
  unfold canonicalBeta1
  push_cast
  let d := natUnit Dstar t
  have hd : (d:ZMod t)=(Dstar:ZMod t) := natUnit_coe Dstar t hD
  have hInv : (↑(d⁻¹):ZMod t)*(Dstar:ZMod t)=1 := by rw [←hd,Units.inv_mul]
  constructor
  · intro h
    have he : (Dstar:ZMod t)*((b:ZMod t)+(q:ZMod t)*((k:ZMod t)+(p:ZMod t)*(j:ZMod t)))=
        (Dstar:ZMod t)*(a t:ZMod t) := by linear_combination h
    have hh := congrArg (fun z:ZMod t=>(↑(d⁻¹):ZMod t)*z) he
    simp only [←mul_assoc,hInv,one_mul] at hh
    exact hh
  · intro h
    rw [h]

end
end DotJac20261227.Eq1946SmallUnits

