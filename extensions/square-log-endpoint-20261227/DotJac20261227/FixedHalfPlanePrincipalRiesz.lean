import DotJac20261227.FixedHalfPlanePrincipal
import OAI.NumberTheory.Jacobsthal.Estimates.RecoveryScale
import OAI.NumberTheory.PrimeGaps.MellinSmoothing

open scoped BigOperators _root_.Erdos970 Interval
open _root_.Set _root_.Complex _root_.MeasureTheory

namespace DotJac20261227.PrincipalFixed
open OAI.Erdos970.Erdos970Dependency.SiegelWalfisz

noncomputable def regularRiesz (X : ℝ) (s : ℂ) : ℂ :=
  -(deriv F s/F s)*rieszKernel s*(X:ℂ)^s

lemma norm_regularRiesz {X : ℝ} (hX : 0 < X) (s : ℂ) :
    ‖regularRiesz X s‖ = ‖deriv F s/F s‖*‖rieszKernel s‖*X^s.re := by
  unfold regularRiesz
  rw [norm_mul,norm_mul,norm_neg,Complex.norm_cpow_eq_rpow_re_of_pos hX]

lemma regularRiesz_differentiable {X : ℝ} (hX : 0 < X)
    {s : ℂ} (hs : (7/8:ℝ)<s.re) : DifferentiableAt ℂ (regularRiesz X) s := by
  have hder : DifferentiableAt ℂ (deriv F) s :=
    (F_differentiable.analyticAt s).deriv.differentiableAt
  have hlog : DifferentiableAt ℂ (fun z => -(deriv F z/F z)) s :=
    (hder.div F_differentiable.differentiableAt (F_nonzero hs)).neg
  have hXC : (X:ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hpow : DifferentiableAt ℂ (fun z:ℂ => (X:ℂ)^z) s := by
    fun_prop (disch := exact Or.inl hXC)
  exact (hlog.mul (differentiableAt_rieszKernel (by linarith))).mul hpow

lemma regularRiesz_strip :
    ∃ C : ℝ, 0<C ∧ ∀ X T : ℝ, 0<X → 0<T →
      (∀ s ∈ Icc (15/16:ℝ) 2 ×ℂ Icc (-T) T,
        ‖deriv F s/F s‖ ≤ C*(modulusHeight 1 T)^3) ∧
      _root_.Erdos970.HolomorphicOn (regularRiesz X)
        (Icc (15/16:ℝ) 2 ×ℂ Icc (-T) T) := by
  obtain ⟨C,hC,hlog⟩ := fixedPlane_principal_logDerivative
  refine ⟨C,hC,?_⟩
  intro X T hX hT
  constructor
  · intro s hs
    have hr := (Complex.mem_reProdIm.mp hs).1
    have hi := (Complex.mem_reProdIm.mp hs).2
    have ht := abs_le.mpr hi
    have h := hlog s.re s.im hr.1 hr.2
    have he : (s.re:ℂ)+I*(s.im:ℂ)=s := by rw [mul_comm]; exact Complex.re_add_im s
    rw [he] at h
    have hH := modulusHeight_ge_one 1 T
    have hH2 : 1 ≤ (modulusHeight 1 T)^2 := by nlinarith [sq_nonneg (modulusHeight 1 T-1)]
    have hH3 : modulusHeight 1 T ≤ (modulusHeight 1 T)^3 := by
      calc
        modulusHeight 1 T = modulusHeight 1 T*1 := by ring
        _ ≤ modulusHeight 1 T*(modulusHeight 1 T)^2 := by gcongr
        _ = _ := by ring
    have hheight : Real.log (|s.im|+6) ≤ modulusHeight 1 T := by
      have hh := Real.log_le_log (by positivity : 0 < |s.im| + 6)
        (show |s.im| + 6 ≤ T + 6 by linarith)
      simpa [modulusHeight,abs_of_nonneg hT.le] using hh
    exact h.trans (mul_le_mul_of_nonneg_left (hheight.trans hH3) hC.le)
  · intro s hs
    have hr := (Complex.mem_reProdIm.mp hs).1.1
    exact (regularRiesz_differentiable hX (show (7/8:ℝ)<s.re by linarith)).differentiableWithinAt

lemma regularRiesz_right_log :
    ∃ B : ℝ, 0≤B ∧ ∀ t : ℝ,
      ‖deriv F ((2:ℂ)+(t:ℂ)*I)/F ((2:ℂ)+(t:ℂ)*I)‖ ≤ B := by
  obtain ⟨C,hC,hbound⟩ := uniform_log_derivative_right
  refine ⟨2+C,by linarith,?_⟩
  intro t
  let s : ℂ := 2+(t:ℂ)*I
  have hs : s.re=2 := by simp [s]
  have hs1 : s≠1 := by intro h; have h' := congrArg Complex.re h; norm_num [hs] at h'
  have hb := hbound 1 (1:DirichletCharacter ℂ 1) s (by rw [hs]; norm_num)
  rw [DirichletCharacter.LFunction_modOne_eq] at hb
  rw [hs] at hb
  norm_num at hb
  have hb' : ‖deriv riemannZeta s/riemannZeta s‖ ≤ 1+C := by simpa only [norm_div] using hb
  have he := zeta_log_derivative_eq (s:=s) (by rw [hs]; norm_num) hs1
  have hp : deriv F s/F s = deriv riemannZeta s/riemannZeta s + 1/(s-1) := by
    rw [he]; ring
  have hn : (1:ℝ) ≤ ‖s-1‖ := by
    have h := Complex.re_le_norm (s-1)
    norm_num [Complex.sub_re,hs] at h
    exact h
  have hpn : ‖(1:ℂ)/(s-1)‖ ≤ 1 := by
    rw [norm_div,norm_one]
    exact (div_le_one (by linarith)).mpr hn
  rw [show (2:ℂ)+(t:ℂ)*I=s by rfl,hp]
  exact (norm_add_le _ _).trans (by linarith [hb',hpn])

lemma regularRiesz_right_tails :
    ∃ B : ℝ, 0≤B ∧ ∀ X T : ℝ, 0<X → 0<T →
      Integrable (fun t:ℝ => regularRiesz X ((2:ℂ)+(t:ℂ)*I)) ∧
      ‖∫ t in Iic (-T), regularRiesz X ((2:ℂ)+(t:ℂ)*I)‖ ≤ 4*B*X^2/T ∧
      ‖∫ t in Ici T, regularRiesz X ((2:ℂ)+(t:ℂ)*I)‖ ≤ 4*B*X^2/T := by
  obtain ⟨B,hB,hbound⟩ := regularRiesz_right_log
  refine ⟨B,hB,?_⟩
  intro X T hX hT
  let D : ℝ := B*X^2
  have hD : 0≤D := by positivity
  have hpoint (t:ℝ) : ‖regularRiesz X ((2:ℂ)+(t:ℂ)*I)‖ ≤ D*((4:ℝ)/(1+t^2)) := by
    have hre : ((2:ℂ)+(t:ℂ)*I).re = 2 := by simp
    rw [norm_regularRiesz hX,hre,Real.rpow_two]
    calc
      _ ≤ B*‖rieszKernel ((2:ℂ)+(t:ℂ)*I)‖*X^2 := by gcongr; exact hbound t
      _ = D*‖rieszKernel ((2:ℂ)+(t:ℂ)*I)‖ := by dsimp [D]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (rieszKernel_norm_bound (by norm_num) t) hD
  have hfcont : Continuous (fun t:ℝ => regularRiesz X ((2:ℂ)+(t:ℂ)*I)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hc : ContinuousAt (fun u:ℝ => (2:ℂ)+(u:ℂ)*I) t := by fun_prop
    have hd : ContinuousAt (regularRiesz X) ((2:ℂ)+(t:ℂ)*I) :=
      (regularRiesz_differentiable (s:=(2:ℂ)+(t:ℂ)*I) hX (by norm_num)).continuousAt
    exact ContinuousAt.comp (f := fun u:ℝ => (2:ℂ)+(u:ℂ)*I) hd hc
  have hg := rieszMajorant_integrable.const_mul D
  have hf : Integrable (fun t:ℝ => regularRiesz X ((2:ℂ)+(t:ℂ)*I)) := by
    apply hg.mono' hfcont.aestronglyMeasurable
    exact Filter.Eventually.of_forall hpoint
  have htail (S : Set ℝ) (hs : (∫ t in S, (4:ℝ)/(1+t^2)) ≤ 4/T) :
      ‖∫ t in S, regularRiesz X ((2:ℂ)+(t:ℂ)*I)‖ ≤ 4*B*X^2/T := by
    calc
      _ ≤ ∫ t in S, ‖regularRiesz X ((2:ℂ)+(t:ℂ)*I)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in S, D*((4:ℝ)/(1+t^2)) :=
        integral_mono (μ := volume.restrict S) hf.norm.integrableOn hg.integrableOn hpoint
      _ = D*(∫ t in S, (4:ℝ)/(1+t^2)) := integral_const_mul _ _
      _ ≤ D*(4/T) := mul_le_mul_of_nonneg_left hs hD
      _ = _ := by dsimp [D]; ring
  exact ⟨hf,htail (Iic (-T)) (rieszMajorant_lower_tail hT),
    htail (Ici T) (rieszMajorant_upper_tail hT)⟩

-- The edge estimates below adapt the pinned RecoveryScale.lean proof to
-- the actual pole-removed function, with the same kernel and contour.
lemma regular_left_edge_bound
    {X left right T C : ℝ} (hX : 0 < X) (hl : 1/2 ≤ left) (hlr : left ≤ right)
    (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hb : ∀ s ∈ Icc left right ×ℂ Icc (-T) T,
      ‖deriv F s/F s‖ ≤ C*(modulusHeight 1 T)^3)
    (hf : _root_.Erdos970.HolomorphicOn (regularRiesz X) (Icc left right ×ℂ Icc (-T) T)) :
    ‖_root_.Erdos970.VIntegral (regularRiesz X) left (-T) T‖ ≤
      4*Real.pi*C*(modulusHeight 1 T)^3*X^left := by
  let B : ℝ := C*(modulusHeight 1 T)^3*X^left
  have hH := modulusHeight_ge_one 1 T
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hTT : -T ≤ T := by linarith
  have hmaps : MapsTo (fun t:ℝ => (left:ℂ)+(t:ℂ)*Complex.I) (Icc (-T) T)
      (Icc left right ×ℂ Icc (-T) T) := by
    intro t ht
    simp only [Complex.mem_reProdIm,show ((left:ℂ)+(t:ℂ)*Complex.I).re = left by simp,
      show ((left:ℂ)+(t:ℂ)*Complex.I).im = t by simp]
    exact ⟨⟨le_rfl,hlr⟩,ht⟩
  have hc : ContinuousOn (fun t:ℝ => regularRiesz X ((left:ℂ)+(t:ℂ)*Complex.I))
      (Icc (-T) T) := hf.continuousOn.comp (by fun_prop) hmaps
  have hfi : IntervalIntegrable (fun t:ℝ => regularRiesz X ((left:ℂ)+(t:ℂ)*Complex.I))
      volume (-T) T := (show ContinuousOn _ (uIcc (-T) T) by simpa only [uIcc_of_le hTT] using hc).intervalIntegrable
  have hg := (rieszMajorant_integrable.const_mul B).intervalIntegrable (a := -T) (b := T)
  have hpoint : ∀ t ∈ Icc (-T) T,
      ‖regularRiesz X ((left:ℂ)+(t:ℂ)*Complex.I)‖ ≤ B*((4:ℝ)/(1+t^2)) := by
    intro t ht
    have hlog := hb _ (hmaps ht)
    rw [norm_regularRiesz hX,show ((left:ℂ)+(t:ℂ)*Complex.I).re = left by simp]
    calc
      _ ≤ (C*(modulusHeight 1 T)^3)*‖rieszKernel ((left:ℂ)+(t:ℂ)*Complex.I)‖*X^left := by gcongr
      _ = B*‖rieszKernel ((left:ℂ)+(t:ℂ)*Complex.I)‖ := by dsimp only [B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (rieszKernel_norm_bound hl t) hB
  have hcomp := intervalIntegral.integral_mono_on hTT hfi.norm hg hpoint
  rw [intervalIntegral.integral_const_mul] at hcomp
  have hmajor := mul_le_mul_of_nonneg_left (rieszMajorant_interval_le T) hB
  rw [norm_VIntegral_eq]
  calc
    _ ≤ ∫ t in (-T)..T, ‖regularRiesz X ((left:ℂ)+(t:ℂ)*Complex.I)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hTT
    _ ≤ B*(4*Real.pi) := hcomp.trans hmajor
    _ = _ := by dsimp only [B]; ring

lemma regular_horizontal_edge_bound
    {X left right T height C : ℝ} (hX : 1 ≤ X) (hl : 1/2 ≤ left) (hlr : left ≤ right)
    (hr : right ≤ 2) (_hT : 0 ≤ T) (hy : |height| = T) (hC : 0 ≤ C)
    (hb : ∀ s ∈ Icc left right ×ℂ Icc (-T) T,
      ‖deriv F s/F s‖ ≤ C*(modulusHeight 1 T)^3)
    (hf : _root_.Erdos970.HolomorphicOn (regularRiesz X) (Icc left right ×ℂ Icc (-T) T)) :
    ‖_root_.Erdos970.HIntegral (regularRiesz X) left right height‖ ≤
      8*C*(modulusHeight 1 T)^3*X^right/(1+T^2) := by
  have hXp : 0 < X := by linarith
  let B : ℝ := C*(modulusHeight 1 T)^3*X^right*((4:ℝ)/(1+T^2))
  have hH := modulusHeight_ge_one 1 T
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hmaps : MapsTo (fun x:ℝ => (x:ℂ)+(height:ℂ)*Complex.I) (Icc left right)
      (Icc left right ×ℂ Icc (-T) T) := by
    intro x hx
    simp only [Complex.mem_reProdIm,show ((x:ℂ)+(height:ℂ)*Complex.I).re = x by simp,
      show ((x:ℂ)+(height:ℂ)*Complex.I).im = height by simp]
    exact ⟨hx,abs_le.mp hy.le⟩
  have hc : ContinuousOn (fun x:ℝ => regularRiesz X ((x:ℂ)+(height:ℂ)*Complex.I))
      (Icc left right) := hf.continuousOn.comp (by fun_prop) hmaps
  have hfi : IntervalIntegrable (fun x:ℝ => regularRiesz X ((x:ℂ)+(height:ℂ)*Complex.I))
      volume left right := (show ContinuousOn _ (uIcc left right) by simpa only [uIcc_of_le hlr] using hc).intervalIntegrable
  have hpoint : ∀ x ∈ Icc left right,
      ‖regularRiesz X ((x:ℂ)+(height:ℂ)*Complex.I)‖ ≤ B := by
    intro x hx
    have hlog := hb _ (hmaps hx)
    have hkernel := rieszKernel_norm_bound (hl.trans hx.1) height
    have hsq : height^2 = T^2 := by rw [← sq_abs height,hy]
    rw [hsq] at hkernel
    have hpow := Real.rpow_le_rpow_of_exponent_le hX hx.2
    rw [norm_regularRiesz hXp,show ((x:ℂ)+(height:ℂ)*Complex.I).re = x by simp]
    calc
      _ ≤ (C*(modulusHeight 1 T)^3)*((4:ℝ)/(1+T^2))*X^right := by gcongr
      _ = B := by dsimp only [B]; ring
  have hcomp := intervalIntegral.integral_mono_on hlr hfi.norm (intervalIntegrable_const (c := B)) hpoint
  rw [intervalIntegral.integral_const] at hcomp
  have hwidth : right-left ≤ 2 := by linarith
  have hwidthB := mul_le_mul_of_nonneg_right hwidth hB
  unfold _root_.Erdos970.HIntegral
  have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun x:ℝ => regularRiesz X ((x:ℂ)+(height:ℂ)*Complex.I)) hlr
  have hbound : ‖∫ x in left..right, regularRiesz X ((x:ℂ)+(height:ℂ)*Complex.I)‖ ≤ 2*B := by
    simp only [smul_eq_mul] at hcomp
    linarith
  apply hbound.trans_eq
  dsimp only [B]
  ring



theorem regularRiesz_contour :
    ∃ C : ℝ, 0<C ∧ ∃ B : ℝ, 0≤B ∧ ∀ X T : ℝ, 1≤X → 0<T →
      ‖mellinFactor * ∫ t:ℝ, regularRiesz X ((2:ℂ)+(t:ℂ)*I)‖ ≤
        (1/(2*Real.pi)) *
          (4*Real.pi*C*(modulusHeight 1 T)^3*X^(15/16:ℝ) +
            16*C*(modulusHeight 1 T)^3*X^2/(1+T^2) + 8*B*X^2/T) := by
  obtain ⟨C,hC,hrect⟩ := regularRiesz_strip
  obtain ⟨B,hB,htails⟩ := regularRiesz_right_tails
  refine ⟨C,hC,B,hB,?_⟩
  intro X T hX hT
  have hXp : 0<X := by linarith
  obtain ⟨hlog,hhol⟩ := hrect X T hXp hT
  obtain ⟨hfi, htlo,hthi⟩ := htails X T hXp hT
  let left : ℝ := 15/16
  have hl : 1/2≤left := by norm_num [left]
  have hlr : left≤2 := by norm_num [left]
  have hleft := regular_left_edge_bound (X:=X) (left:=left) (right:=2) (T:=T)
    hXp hl hlr hT.le hC.le hlog hhol
  have hdown := regular_horizontal_edge_bound (X:=X) (left:=left) (right:=2) (T:=T)
    (height:=-T) hX hl hlr le_rfl hT.le
    (by rw [abs_neg,abs_of_nonneg hT.le]) hC.le hlog hhol
  have hup := regular_horizontal_edge_bound (X:=X) (left:=left) (right:=2) (T:=T)
    (height:=T) hX hl hlr le_rfl hT.le (abs_of_nonneg hT.le) hC.le hlog hhol
  have hshift := norm_full_vertical_shift_le (regularRiesz X) left 2 T hlr hT.le hhol hfi
  have hv : ‖_root_.Erdos970.VerticalIntegral (regularRiesz X) 2‖ =
      ‖∫ t:ℝ, regularRiesz X ((2:ℂ)+(t:ℂ)*I)‖ := by
    simpa using norm_verticalIntegral_eq (regularRiesz X) 2
  rw [norm_mul,norm_mellinFactor,←hv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := add_le_add (add_le_add (add_le_add (add_le_add htlo hleft) hdown) hup) hthi
  rw [Real.rpow_two] at hh
  have hshift' := hshift
  norm_num only [Complex.ofReal_ofNat] at hshift'
  exact (hshift'.trans hh).trans_eq (by dsimp [left]; ring)

end DotJac20261227.PrincipalFixed