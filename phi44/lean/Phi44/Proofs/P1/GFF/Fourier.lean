module

public import Phi44.Defs.P1.Continuum
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Fourier coordinates and the cutoff estimate for the continuum Gaussian field. -/

public noncomputable section

open MeasureTheory FourierTransform Topology Filter WithLp
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap ContDiff Distributions ComplexConjugate

namespace Phi44.Proofs.GFF

abbrev E4 := EuclideanSpace ℝ (Fin 4)

abbrev Frequency := Lp ℂ 2 (volume : Measure E4)

private def angularScale : ℝ := 2 * Real.pi

private theorem angularScale_pos : 0 < angularScale := by
  unfold angularScale
  positivity

private theorem norm_eq_euclidNorm (x : E4) : ‖x‖ = euclidNorm (ofLp x) := by
  rw [EuclideanSpace.norm_eq]
  simp [euclidNorm, Real.norm_eq_abs, sq_abs]

private theorem inner_eq_dot (x p : E4) : ⟪x, p⟫ = ∑ i : Fin 4, p i * x i := by
  simp [PiLp.inner_apply, mul_comm]

private def testSchwartz {Q : Set (Fin 4 → ℝ)} (u : TestFn Q) : 𝓢(E4, ℂ) :=
  ((u.hasCompactSupport.comp_homeomorph (PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ))).comp_left
      (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (u.contDiff.comp (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 4 => ℝ)).contDiff))

private theorem testSchwartz_apply {Q : Set (Fin 4 → ℝ)} (u : TestFn Q) (x : E4) :
    testSchwartz u x = (u (ofLp x) : ℂ) := rfl

private theorem fourier_testSchwartz {Q : Set (Fin 4 → ℝ)} (u : TestFn Q) (ξ : E4) :
    (𝓕 (testSchwartz u)) ξ = fourierR4 u (ofLp (angularScale • ξ)) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', fourierR4]
  rw [← (PiLp.volume_preserving_ofLp (Fin 4)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with x
  rw [testSchwartz_apply]
  simp only [fourierIntegrand, smul_eq_mul, ← inner_eq_dot, inner_smul_right]
  unfold angularScale
  push_cast
  ring_nf

private theorem lintegral_angular (f : (Fin 4 → ℝ) → ℝ≥0∞) :
    (∫⁻ ξ : E4, f (ofLp (angularScale • ξ))) =
      ENNReal.ofReal (angularScale⁻¹ ^ 4) * ∫⁻ p, f p := by
  let e : E4 ≃ᵐ E4 :=
    (Homeomorph.smul (isUnit_iff_ne_zero.mpr angularScale_pos.ne').unit).toMeasurableEquiv
  change (∫⁻ ξ, f (ofLp (e ξ))) = _
  rw [← lintegral_map_equiv (fun ξ => f (ofLp ξ)) e]
  change (∫⁻ ξ, f (ofLp ξ) ∂Measure.map (fun x : E4 => angularScale • x) volume) = _
  rw [Measure.map_addHaar_smul volume angularScale_pos.ne', finrank_euclideanSpace_fin,
    lintegral_smul_measure, abs_of_nonneg (by positivity), ← inv_pow, smul_eq_mul]
  exact congrArg (ENNReal.ofReal (angularScale⁻¹ ^ 4) * ·)
    ((PiLp.volume_preserving_ofLp (Fin 4)).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.measurableEmbedding f)

private def weight (s : ℝ) (ξ : E4) : ℝ :=
  (1 + ‖angularScale • ξ‖ ^ 2) ^ (s / 2)

private theorem weight_nonneg (s : ℝ) (ξ : E4) : 0 ≤ weight s ξ := by
  unfold weight
  positivity

private theorem weight_sq (s : ℝ) (ξ : E4) :
    weight s ξ ^ 2 = (1 + ‖angularScale • ξ‖ ^ 2) ^ s := by
  rw [weight, ← Real.rpow_mul_natCast (by positivity)]
  congr 1
  norm_num

private theorem weight_mul_neg (s : ℝ) (ξ : E4) : weight s ξ * weight (-s) ξ = 1 := by
  unfold weight
  rw [← Real.rpow_add (by positivity : 0 < 1 + ‖angularScale • ξ‖ ^ 2)]
  have : s / 2 + -s / 2 = 0 := by ring
  rw [this, Real.rpow_zero]

private theorem weight_growth (s : ℝ) : (weight s).HasTemperateGrowth :=
  (Function.hasTemperateGrowth_one_add_norm_sq_rpow E4 (s / 2)).comp
    (angularScale • ContinuousLinearMap.id ℝ E4).hasTemperateGrowth

private theorem complexWeight_growth (s : ℝ) :
    (fun ξ : E4 => (weight s ξ : ℂ)).HasTemperateGrowth :=
  Complex.ofRealCLM.hasTemperateGrowth.comp (weight_growth s)

private def weighted (s : ℝ) : 𝓢(E4, ℂ) →L[ℂ] 𝓢(E4, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun ξ : E4 => (weight s ξ : ℂ))

private theorem weighted_apply (s : ℝ) (f : 𝓢(E4, ℂ)) (ξ : E4) :
    weighted s f ξ = (weight s ξ : ℂ) * f ξ :=
  SchwartzMap.smulLeftCLM_apply_apply (complexWeight_growth s) f ξ

def testFrequency {Q : Set (Fin 4 → ℝ)} (s : ℝ) (u : TestFn Q) : Frequency :=
  (weighted s (𝓕 (testSchwartz u))).toLp 2 volume

theorem testFrequency_add {Q : Set (Fin 4 → ℝ)} (s : ℝ) (u v : TestFn Q) :
    testFrequency s (u + v) = testFrequency s u + testFrequency s v := by
  have h : testSchwartz (u + v) = testSchwartz u + testSchwartz v := by
    ext x
    simp [testSchwartz_apply]
  change SchwartzMap.toLpCLM ℂ ℂ 2 volume (weighted s (𝓕 (testSchwartz (u + v)))) = _
  rw [h]
  change SchwartzMap.toLpCLM ℂ ℂ 2 volume
    (weighted s (fourierCLM ℂ 𝓢(E4, ℂ) (testSchwartz u + testSchwartz v))) = _
  rw [map_add, map_add, map_add]
  rfl

theorem testFrequency_smul {Q : Set (Fin 4 → ℝ)} (s c : ℝ) (u : TestFn Q) :
    testFrequency s (c • u) = c • testFrequency s u := by
  have h : testSchwartz (c • u) = (c : ℂ) • testSchwartz u := by
    ext x
    simp [testSchwartz_apply, smul_eq_mul]
  change SchwartzMap.toLpCLM ℂ ℂ 2 volume (weighted s (𝓕 (testSchwartz (c • u)))) = _
  rw [h, fourier_smul, map_smul, map_smul]
  rfl

private theorem enorm_toLp_sq (f : 𝓢(E4, ℂ)) :
    ‖f.toLp 2 volume‖ₑ ^ 2 = ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 := by
  rw [Lp.enorm_def, eLpNorm_congr_ae (SchwartzMap.coeFn_toLp f 2 volume)]
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (p := 2) (by norm_num)
    f.continuous.aestronglyMeasurable
  norm_num only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at h
  change _ ^ ((2 : ℕ) : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ ((2 : ℕ) : ℝ) at h
  simpa only [ENNReal.rpow_natCast] using h

theorem testFrequency_norm {Q : Set (Fin 4 → ℝ)} (s : ℝ) (u : TestFn Q) :
    ‖testFrequency s u‖ₑ = sobolevNorm s u := by
  have key : ‖testFrequency s u‖ₑ ^ 2 =
      ENNReal.ofReal (angularScale⁻¹ ^ 4) *
        ∫⁻ p, ENNReal.ofReal ((1 + euclidNorm p ^ 2) ^ s) * ‖fourierR4 u p‖ₑ ^ 2 := by
    unfold testFrequency
    rw [enorm_toLp_sq, ← lintegral_angular]
    congr 1
    ext ξ
    rw [weighted_apply, fourier_testSchwartz, enorm_mul, mul_pow, ← ofReal_norm,
      Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _), ← ENNReal.ofReal_pow
        (weight_nonneg _ _), weight_sq, norm_eq_euclidNorm]
  rw [sobolevNorm, ← show angularScale = 2 * Real.pi from rfl, ← key, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem peetre_inequality (k p : E4) : 1 + ‖p‖ ^ 2 ≤ 2 * (1 + ‖k‖ ^ 2) * (1 + ‖k - p‖ ^ 2) := by
  have h1 : ‖p‖ ≤ ‖k‖ + ‖k - p‖ := by
    calc ‖p‖ = ‖k - (k - p)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖k‖ + ‖k - p‖ := norm_sub_le _ _
  have h2 : ‖p‖ ^ 2 ≤ 2 * ‖k‖ ^ 2 + 2 * ‖k - p‖ ^ 2 := by
    nlinarith [sq_nonneg (‖k‖ - ‖k - p‖), norm_nonneg p, norm_nonneg k, norm_nonneg (k - p)]
  nlinarith [sq_nonneg ‖k‖, sq_nonneg ‖k - p‖, mul_nonneg (sq_nonneg ‖k‖) (sq_nonneg ‖k - p‖)]

/-- The Sobolev weight of order `-u` at `ξ`, in terms of the one of order `u` at `ξ - a`. -/
private theorem weight_neg_sq_le (u : ℝ) (hu : 0 ≤ u) (ξ a : E4) :
    weight (-u) ξ ^ 2 ≤
      2 ^ u * (1 + ‖angularScale • a‖ ^ 2) ^ (-u) * weight u (ξ - a) ^ 2 := by
  rw [weight_sq, weight_sq, smul_sub]
  set k : E4 := angularScale • ξ
  set P : E4 := angularScale • a
  have hX : 0 < 1 + ‖k‖ ^ 2 := by positivity
  have hY : 0 < 1 + ‖k - P‖ ^ 2 := by positivity
  have hZ : 0 < 1 + ‖P‖ ^ 2 := by positivity
  have hp := peetre_inequality k P
  have h1 : (1 + ‖P‖ ^ 2) ^ u ≤ 2 ^ u * (1 + ‖k‖ ^ 2) ^ u * (1 + ‖k - P‖ ^ 2) ^ u := by
    calc (1 + ‖P‖ ^ 2) ^ u ≤ (2 * (1 + ‖k‖ ^ 2) * (1 + ‖k - P‖ ^ 2)) ^ u :=
          Real.rpow_le_rpow hZ.le hp hu
      _ = _ := by rw [Real.mul_rpow (by positivity) hY.le, Real.mul_rpow (by positivity) hX.le]
  rw [Real.rpow_neg hX.le, Real.rpow_neg hZ.le]
  have hXu : 0 < (1 + ‖k‖ ^ 2) ^ u := Real.rpow_pos_of_pos hX u
  have hZu : 0 < (1 + ‖P‖ ^ 2) ^ u := Real.rpow_pos_of_pos hZ u
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ hXu hZu]
  nlinarith [h1]

private theorem integrable_inv_sq_mul_rpow {u : ℝ} (hu : 1 < u) :
    Integrable (fun p : E4 => (‖p‖ ^ 2)⁻¹ * (1 + ‖p‖ ^ 2) ^ (-u)) := by
  have hdim : Module.finrank ℝ (E4) = 4 := finrank_euclideanSpace_fin
  have hmeas : Measurable
      (fun p : E4 => (‖p‖ ^ 2)⁻¹ * (1 + ‖p‖ ^ 2) ^ (-u)) := by
    fun_prop
  have h1 : IntegrableOn (fun p : E4 => (‖p‖ ^ 2)⁻¹ * (1 + ‖p‖ ^ 2) ^ (-u))
      (Metric.ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := 2)
      (by rw [hdim]; norm_num) (by rw [hdim]; norm_num) ?_ hmeas.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun x => ?_
    have h0 : 0 ≤ (‖x‖ ^ 2)⁻¹ * (1 + ‖x‖ ^ 2) ^ (-u) := by positivity
    rw [Real.norm_of_nonneg h0, one_mul, Real.rpow_neg (norm_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ)
      from rfl, Real.rpow_natCast]
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖x‖]) (by linarith))
  have h2 : IntegrableOn (fun p : E4 => (‖p‖ ^ 2)⁻¹ * (1 + ‖p‖ ^ 2) ^ (-u))
      (Metric.ball 0 1)ᶜ := by
    have hg := integrable_rpow_neg_one_add_norm_sq (E := E4) (μ := volume)
      (r := 2 * u + 2) (by rw [hdim]; push_cast; linarith)
    refine (hg.const_mul 2).integrableOn.mono' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' (measurableSet_ball.compl)).mpr (Filter.Eventually.of_forall
      fun x hx => ?_)
    have hx1 : 1 ≤ ‖x‖ := by simpa using hx
    have h0 : 0 ≤ (‖x‖ ^ 2)⁻¹ * (1 + ‖x‖ ^ 2) ^ (-u) := by positivity
    rw [Real.norm_of_nonneg h0]
    have e : (1 + ‖x‖ ^ 2) ^ (-(2 * u + 2) / 2) = (1 + ‖x‖ ^ 2) ^ (-u) * (1 + ‖x‖ ^ 2)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]
      congr 1; ring
    rw [e]
    have : (‖x‖ ^ 2)⁻¹ ≤ 2 * (1 + ‖x‖ ^ 2)⁻¹ := by
      rw [← one_div, ← one_div, div_le_iff₀ (by positivity)]
      field_simp
      nlinarith
    calc (‖x‖ ^ 2)⁻¹ * (1 + ‖x‖ ^ 2) ^ (-u) ≤ 2 * (1 + ‖x‖ ^ 2)⁻¹ * (1 + ‖x‖ ^ 2) ^ (-u) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = 2 * ((1 + ‖x‖ ^ 2) ^ (-u) * (1 + ‖x‖ ^ 2)⁻¹) := by ring
  have := h1.union h2
  rwa [Set.union_compl_self, integrableOn_univ] at this


/-- A smooth compactly supported cutoff which equals one on the cube. -/
theorem exists_cube_cutoff (a : Fin 4 → ℝ) (side : ℝ)
    (O : Matrix.orthogonalGroup (Fin 4) ℝ) :
    ∃ χ : E4 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      ∀ x : E4, ofLp x ∈ cube a side O → χ x = 1 := by
  have hc : IsCompact (cube a side O) := by
    refine isCompact_Icc.image ?_
    unfold Matrix.mulVec
    fun_prop
  obtain ⟨r, hr⟩ := (hc.image (PiLp.continuous_toLp 2 _)).isBounded.subset_ball (0 : E4)
  let b : ContDiffBump (0 : E4) :=
    ⟨max 1 r, max 1 r + 1, lt_of_lt_of_le zero_lt_one (le_max_left _ _), lt_add_one _⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun x hx => b.one_of_mem_closedBall ?_⟩
  have hb : x ∈ Metric.ball (0 : E4) r := hr ⟨_, hx, rfl⟩
  exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hb).le.trans (le_max_right _ _))

/-- A cutoff together with the smoothness and support needed for modulation. -/
structure Cutoff where
  toFun : E4 → ℝ
  smooth : ContDiff ℝ ∞ toFun
  compact : HasCompactSupport toFun

private def modFun (χ : Cutoff) (p : E4) : E4 → ℂ :=
  fun x => (χ.toFun x : ℂ) * Complex.exp (-(⟪x, p⟫ : ℂ) * angularScale * Complex.I)

private def modulate (χ : Cutoff) (p : E4) : 𝓢(E4, ℂ) :=
  ((χ.compact.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero).mul_right
    (f' := fun x => Complex.exp (-(⟪x, p⟫ : ℂ) * angularScale * Complex.I))).toSchwartzMap
    ((Complex.ofRealCLM.contDiff.comp χ.smooth).mul (Complex.contDiff_exp.comp
      (((Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const)).neg.mul
        contDiff_const).mul contDiff_const)))

private theorem modulate_apply (χ : Cutoff) (p x : E4) :
    modulate χ p x = modFun χ p x := rfl

private theorem inv_modulate (χ : Cutoff) (p ξ : E4) :
    (𝓕⁻ (modulate χ p)) ξ = (𝓕⁻ (modulate χ 0)) (ξ - p) := by
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq',
    Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [modulate_apply, modFun, smul_eq_mul, inner_sub_right, inner_zero_right,
    Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [mul_left_comm, ← Complex.exp_add]
  unfold angularScale
  push_cast
  ring_nf

private theorem weighted_norm_sq (s : ℝ) (f : 𝓢(E4, ℂ)) (ξ : E4) :
    ‖weighted s f ξ‖ ^ 2 = weight s ξ ^ 2 * ‖f ξ‖ ^ 2 := by
  rw [weighted_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _),
    mul_pow]

private theorem weighted_integrable (s : ℝ) (f : 𝓢(E4, ℂ)) :
    Integrable fun ξ => weight s ξ ^ 2 * ‖f ξ‖ ^ 2 := by
  have h := ((weighted s f).memLp 2 volume).integrable_norm_pow (p := 2) (by norm_num)
  exact h.congr (Eventually.of_forall (weighted_norm_sq s f))

private def kernel (χ : Cutoff) (s : ℝ) (p : E4) : 𝓢(E4, ℂ) :=
  (weighted (-s) (𝓕⁻ (modulate χ p))).postcompCLM Complex.conjCLE.toContinuousLinearMap

private theorem kernel_apply (χ : Cutoff) (s : ℝ) (p ξ : E4) :
    kernel χ s p ξ = conj ((weight (-s) ξ : ℂ) * (𝓕⁻ (modulate χ 0)) (ξ - p)) := by
  rw [kernel, SchwartzMap.postcompCLM_apply, weighted_apply, inv_modulate]
  rfl

private theorem kernel_norm_sq (χ : Cutoff) (s : ℝ) (p ξ : E4) :
    ‖kernel χ s p ξ‖ ^ 2 =
      weight (-s) ξ ^ 2 * ‖(𝓕⁻ (modulate χ 0)) (ξ - p)‖ ^ 2 := by
  rw [kernel, SchwartzMap.postcompCLM_apply]
  change ‖conj (weighted (-s) (𝓕⁻ (modulate χ p)) ξ)‖ ^ 2 = _
  rw [Complex.norm_conj, weighted_norm_sq, inv_modulate]

/-- Evaluation of the Fourier transform after multiplication by the cutoff. -/
def cutoffEvaluation (χ : Cutoff) (s : ℝ) (p : E4) : Frequency →L[ℂ] ℂ :=
  innerSL ℂ ((kernel χ s p).toLp 2 volume)

theorem measurable_cutoffEvaluation (χ : Cutoff) (s : ℝ) (h : Frequency) :
    Measurable fun p : E4 => cutoffEvaluation χ s p h := by
  have heq (p : E4) : cutoffEvaluation χ s p h =
      ∫ ξ, conj (kernel χ s p ξ) * h ξ := by
    rw [cutoffEvaluation, innerSL_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [SchwartzMap.coeFn_toLp (kernel χ s p) 2 volume] with ξ hξ
    rw [hξ, RCLike.inner_apply']
  simp_rw [heq, kernel_apply, starRingEnd_self_apply]
  have hg : StronglyMeasurable (fun z : E4 × E4 =>
      (weight (-s) z.2 : ℂ) * (𝓕⁻ (modulate χ 0)) (z.2 - z.1) * h z.2) := by
    refine Measurable.stronglyMeasurable (Measurable.mul ?_ ((Lp.stronglyMeasurable h).measurable.comp
      measurable_snd))
    unfold weight
    fun_prop
  exact hg.integral_prod_right'.measurable

private def cutoffConstant (χ : Cutoff) (s : ℝ) : ℝ :=
  2 ^ s * ∫ ξ, weight s ξ ^ 2 * ‖(𝓕⁻ (modulate χ 0)) ξ‖ ^ 2

private theorem cutoffConstant_nonneg (χ : Cutoff) (s : ℝ) : 0 ≤ cutoffConstant χ s :=
  mul_nonneg (by positivity) (integral_nonneg fun ξ => by positivity)

private theorem cutoffEvaluation_bound (χ : Cutoff) {s : ℝ} (hs : 0 ≤ s) (p : E4) :
    ‖cutoffEvaluation χ s p‖ ^ 2 ≤ cutoffConstant χ s *
      (1 + ‖angularScale • p‖ ^ 2) ^ (-s) := by
  let f : 𝓢(E4, ℂ) := 𝓕⁻ (modulate χ 0)
  let g : E4 → ℝ := fun ξ => weight s ξ ^ 2 * ‖f ξ‖ ^ 2
  have hg : Integrable g := weighted_integrable s f
  rw [cutoffEvaluation, innerSL_apply_norm, SchwartzMap.norm_toLp' (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat]
  have hnon : 0 ≤ ∫ ξ : E4, ‖kernel χ s p ξ‖ ^ (2 : ℝ) :=
    integral_nonneg fun ξ => by positivity
  rw [← Real.rpow_mul_natCast hnon]
  norm_num [Real.rpow_natCast]
  have hbound : ∀ ξ : E4, ‖kernel χ s p ξ‖ ^ 2 ≤
      (2 ^ s * (1 + ‖angularScale • p‖ ^ 2) ^ (-s)) * g (ξ - p) := by
    intro ξ
    rw [kernel_norm_sq]
    exact (mul_le_mul_of_nonneg_right (weight_neg_sq_le s hs ξ p) (sq_nonneg _)).trans_eq (by
      unfold g f
      ring)
  calc (∫ ξ, ‖kernel χ s p ξ‖ ^ 2)
      ≤ ∫ ξ, (2 ^ s * (1 + ‖angularScale • p‖ ^ 2) ^ (-s)) * g (ξ - p) :=
        integral_mono_of_nonneg (Eventually.of_forall fun ξ => sq_nonneg _)
          ((hg.comp_sub_right p).const_mul _) (Eventually.of_forall hbound)
    _ = _ := by rw [integral_const_mul, integral_sub_right_eq_self]; unfold cutoffConstant g f; ring

private theorem cutoffEvaluation_test {Q : Set (Fin 4 → ℝ)} (χ : Cutoff)
    (hχ : ∀ x : E4, ofLp x ∈ Q → χ.toFun x = 1) (s : ℝ) (p : E4) (u : TestFn Q) :
    cutoffEvaluation χ s p (testFrequency s u) = fourierR4 u (ofLp (angularScale • p)) := by
  rw [← fourier_testSchwartz, cutoffEvaluation, innerSL_apply_apply, testFrequency,
    SchwartzMap.inner_toL2_toL2_eq (kernel χ s p) (weighted s (𝓕 (testSchwartz u))) volume]
  have hi : ∫ ξ, inner ℂ (kernel χ s p ξ) (weighted s (𝓕 (testSchwartz u)) ξ) =
      ∫ ξ, (𝓕 (testSchwartz u)) ξ * (𝓕⁻ (modulate χ p)) ξ := by
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [RCLike.inner_apply']
    rw [kernel, SchwartzMap.postcompCLM_apply]
    change conj (conj (weighted (-s) (𝓕⁻ (modulate χ p)) ξ)) * _ = _
    rw [starRingEnd_self_apply, weighted_apply, weighted_apply]
    have hw : (weight s ξ : ℂ) * (weight (-s) ξ : ℂ) = 1 := by
      exact_mod_cast weight_mul_neg s ξ
    calc _ = ((weight s ξ : ℂ) * (weight (-s) ξ : ℂ)) *
        ((𝓕 (testSchwartz u)) ξ * (𝓕⁻ (modulate χ p)) ξ) := by ring
      _ = _ := by rw [hw, one_mul]
  rw [hi, SchwartzMap.integral_fourier_mul_eq, fourier_fourierInv_eq, SchwartzMap.fourier_coe,
    Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hu : (χ.toFun x : ℂ) * testSchwartz u x = testSchwartz u x := by
    by_cases hx : ofLp x ∈ Q
    · simp [hχ x hx]
    · have hzero : u (ofLp x) = 0 := by
        by_contra hn
        exact hx (interior_subset (u.tsupport_subset (subset_tsupport _ hn)))
      simp [testSchwartz_apply, hzero]
  simp only [modulate_apply, modFun, smul_eq_mul]
  calc _ = ((χ.toFun x : ℂ) * testSchwartz u x) *
        Complex.exp (-(⟪x, p⟫ : ℂ) * angularScale * Complex.I) := by ring
    _ = _ := by
      rw [hu, mul_comm]
      congr 2
      unfold angularScale
      push_cast
      ring

private def traceFun (χ : Cutoff) (s ν : ℝ) (h : Frequency) (p : E4) : ℂ :=
  ((Real.sqrt ν * ‖angularScale • p‖)⁻¹ : ℝ) • cutoffEvaluation χ s p h

private theorem measurable_traceFun (χ : Cutoff) (s ν : ℝ) (h : Frequency) :
    Measurable (traceFun χ s ν h) := by
  unfold traceFun
  exact (by fun_prop : Measurable fun p : E4 => (Real.sqrt ν * ‖angularScale • p‖)⁻¹).smul
    (measurable_cutoffEvaluation χ s h)

private theorem traceFun_norm_sq (χ : Cutoff) (s ν : ℝ) (hν : 0 ≤ ν)
    (h : Frequency) (p : E4) :
    ‖traceFun χ s ν h p‖ ^ 2 =
      (ν * ‖angularScale • p‖ ^ 2)⁻¹ * ‖cutoffEvaluation χ s p h‖ ^ 2 := by
  rw [traceFun, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, mul_pow,
    Real.sq_sqrt hν]

private def traceWeight (s : ℝ) (p : E4) : ℝ :=
  (‖angularScale • p‖ ^ 2)⁻¹ * (1 + ‖angularScale • p‖ ^ 2) ^ (-s)

private theorem traceWeight_integrable {s : ℝ} (hs : 1 < s) : Integrable (traceWeight s) :=
  (integrable_inv_sq_mul_rpow hs).comp_smul angularScale_pos.ne'

private theorem traceFun_bound (χ : Cutoff) {s ν : ℝ} (hs : 0 ≤ s) (hν : 0 ≤ ν)
    (h : Frequency) (p : E4) :
    ‖traceFun χ s ν h p‖ ^ 2 ≤ (ν⁻¹ * cutoffConstant χ s * ‖h‖ ^ 2) * traceWeight s p := by
  have he := pow_le_pow_left₀ (norm_nonneg _) ((cutoffEvaluation χ s p).le_opNorm h) 2
  rw [mul_pow] at he
  have h := he.trans (mul_le_mul_of_nonneg_right (cutoffEvaluation_bound χ hs p) (sq_nonneg ‖h‖))
  rw [traceFun_norm_sq χ s ν hν, mul_inv]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  unfold traceWeight
  ring

private theorem traceFun_memLp (χ : Cutoff) {s ν : ℝ} (hs : 1 < s) (hν : 0 < ν)
    (h : Frequency) : MemLp (traceFun χ s ν h) 2 volume := by
  have hm : AEStronglyMeasurable (traceFun χ s ν h) volume :=
    (measurable_traceFun χ s ν h).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine ((traceWeight_integrable hs).const_mul (ν⁻¹ * cutoffConstant χ s * ‖h‖ ^ 2)).mono'
    (hm.norm.pow _) (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact traceFun_bound χ (by linarith) hν.le h p

/-- The covariance factor from Sobolev Fourier coordinates to white-noise coordinates. -/
def cutoffTrace (χ : Cutoff) {s ν : ℝ} (hs : 1 < s) (hν : 0 < ν) :
    Frequency →L[ℝ] Frequency :=
  let v := fun h => (traceFun_memLp χ hs hν h).toLp (traceFun χ s ν h)
  let L : Frequency →ₗ[ℝ] Frequency :=
    { toFun := v
      map_add' h k := by
        apply Lp.ext
        filter_upwards [(traceFun_memLp χ hs hν (h + k)).coeFn_toLp,
          (traceFun_memLp χ hs hν h).coeFn_toLp, (traceFun_memLp χ hs hν k).coeFn_toLp,
          Lp.coeFn_add (v h) (v k)] with p h₁ h₂ h₃ h₄
        change v (h + k) p = (v h + v k) p
        rw [h₁, h₄, Pi.add_apply]
        change _ = (traceFun_memLp χ hs hν h).toLp _ p + (traceFun_memLp χ hs hν k).toLp _ p
        rw [h₂, h₃]
        simp only [traceFun, map_add, smul_add]
      map_smul' c h := by
        apply Lp.ext
        filter_upwards [(traceFun_memLp χ hs hν (c • h)).coeFn_toLp,
          (traceFun_memLp χ hs hν h).coeFn_toLp, Lp.coeFn_smul c (v h)] with p h₁ h₂ h₃
        change v (c • h) p = (c • v h) p
        rw [h₁, h₃, Pi.smul_apply]
        change _ = c • (traceFun_memLp χ hs hν h).toLp _ p
        rw [h₂]
        let ell := (cutoffEvaluation χ s p).restrictScalars ℝ
        change _ • ell (c • h) = c • _ • ell h
        rw [map_smul]
        exact smul_comm _ _ _ }
  let g := traceWeight s
  have hg := traceWeight_integrable hs
  have hg0 : ∀ p, 0 ≤ g p := fun p => by unfold g traceWeight; positivity
  let C := cutoffConstant χ s
  have hC := cutoffConstant_nonneg χ s
  let K := ν⁻¹ * C * ∫ p, g p
  have hK : 0 ≤ K := by
    exact mul_nonneg (mul_nonneg (by positivity) hC) (integral_nonneg hg0)
  L.mkContinuous (Real.sqrt K) (by
    intro h
    have hnorm : ‖L h‖ ^ 2 = ∫ p, ‖traceFun χ s ν h p‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq]
      apply integral_congr_ae
      filter_upwards [(traceFun_memLp χ hs hν h).coeFn_toLp] with p hp
      change ‖v h p‖ ^ 2 = _
      rw [hp]
    have hle : ‖L h‖ ^ 2 ≤ (ν⁻¹ * C * ‖h‖ ^ 2) * ∫ p, g p := by
      rw [hnorm, ← integral_const_mul]
      exact integral_mono_of_nonneg (Eventually.of_forall fun p => sq_nonneg _)
        (hg.const_mul _) (Eventually.of_forall (traceFun_bound χ (by linarith) hν.le h))
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hK]
    calc _ ≤ _ := hle
      _ = _ := by unfold K; ring)

private theorem cutoffTrace_ae (χ : Cutoff) {s ν : ℝ} (hs : 1 < s) (hν : 0 < ν)
    (h : Frequency) : cutoffTrace χ hs hν h =ᵐ[volume] traceFun χ s ν h :=
  (traceFun_memLp χ hs hν h).coeFn_toLp

private theorem lp_enorm_sq (h : Frequency) : ‖h‖ₑ ^ 2 = ∫⁻ p, ‖h p‖ₑ ^ 2 := by
  rw [Lp.enorm_def]
  have hx := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) (Lp.aestronglyMeasurable h)
  norm_num only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at hx
  change _ ^ ((2 : ℕ) : ℝ) = ∫⁻ p, ‖h p‖ₑ ^ ((2 : ℕ) : ℝ) at hx
  simpa only [ENNReal.rpow_natCast] using hx

theorem cutoffTrace_variance {Q : Set (Fin 4 → ℝ)} (χ : Cutoff)
    (hχ : ∀ x : E4, ofLp x ∈ Q → χ.toFun x = 1) {s ν : ℝ}
    (hs : 1 < s) (hν : 0 < ν) (u : TestFn Q) :
    ‖cutoffTrace χ hs hν (testFrequency s u)‖ₑ ^ 2 = gffVariance ν u := by
  rw [lp_enorm_sq, gffVariance, ← show angularScale = 2 * Real.pi from rfl, ← lintegral_angular]
  refine lintegral_congr_ae ?_
  filter_upwards [cutoffTrace_ae χ hs hν (testFrequency s u), (volume : Measure E4).ae_ne 0]
    with p hp hp0
  rw [hp, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    traceFun_norm_sq χ s ν hν.le, cutoffEvaluation_test χ hχ,
    ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← norm_eq_euclidNorm]
  rw [mul_comm, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos]
  exact mul_pos hν (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (smul_ne_zero angularScale_pos.ne' hp0)))

private theorem sum_sq_real_inner_le {ι : Type*} (e : HilbertBasis ι ℝ Frequency)
    (F : Finset ι) (x : Frequency) : ∑ i ∈ F, ⟪x, e i⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm x] using
    e.orthonormal.sum_inner_products_le (s := F) x

private theorem sum_sq_functional_le {ι : Type*} (e : HilbertBasis ι ℝ Frequency)
    (F : Finset ι) (L : Frequency →L[ℝ] ℝ) : ∑ i ∈ F, L (e i) ^ 2 ≤ ‖L‖ ^ 2 := by
  let r := (InnerProductSpace.toDual ℝ Frequency).symm L
  have hr (x : Frequency) : L x = ⟪r, x⟫ := by
    exact InnerProductSpace.toDual_symm_apply.symm
  simpa only [← hr, r, LinearIsometryEquiv.norm_map] using sum_sq_real_inner_le e F r

private theorem sum_sq_cutoffEvaluation {ι : Type*} (e : HilbertBasis ι ℝ Frequency)
    (χ : Cutoff) {s : ℝ} (hs : 0 ≤ s) (F : Finset ι) (p : E4) :
    ∑ i ∈ F, ‖cutoffEvaluation χ s p (e i)‖ ^ 2 ≤
      2 * (cutoffConstant χ s * (1 + ‖angularScale • p‖ ^ 2) ^ (-s)) := by
  let ell := cutoffEvaluation χ s p
  let R := Complex.reCLM.comp (ell.restrictScalars ℝ)
  let I := Complex.imCLM.comp (ell.restrictScalars ℝ)
  have hR : ‖R‖ ≤ ‖ell‖ :=
    R.opNorm_le_bound (norm_nonneg _) fun x =>
      (Complex.abs_re_le_norm (ell x)).trans (ell.le_opNorm x)
  have hI : ‖I‖ ≤ ‖ell‖ :=
    I.opNorm_le_bound (norm_nonneg _) fun x =>
      (Complex.abs_im_le_norm (ell x)).trans (ell.le_opNorm x)
  change ∑ i ∈ F, ‖ell (e i)‖ ^ 2 ≤ _
  calc ∑ i ∈ F, ‖ell (e i)‖ ^ 2
    _ = ∑ i ∈ F, (R (e i) ^ 2 + I (e i) ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      rfl
    _ ≤ ‖R‖ ^ 2 + ‖I‖ ^ 2 := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (sum_sq_functional_le e F R) (sum_sq_functional_le e F I)
    _ ≤ 2 * ‖ell‖ ^ 2 := by rw [two_mul]; gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (cutoffEvaluation_bound χ hs p) (by norm_num)

private theorem tsum_sq_cutoffTrace_lt_top {ι : Type*} [Countable ι]
    (e : HilbertBasis ι ℝ Frequency) (χ : Cutoff) {s ν : ℝ} (hs : 1 < s) (hν : 0 < ν) :
    ∑' i, ‖cutoffTrace χ hs hν (e i)‖ₑ ^ 2 < ⊤ := by
  have hmeas (i : ι) : AEMeasurable (fun p => ‖traceFun χ s ν (e i) p‖ₑ ^ 2) volume :=
    ((measurable_traceFun χ s ν (e i)).enorm.pow_const _).aemeasurable
  have key (i : ι) : ‖cutoffTrace χ hs hν (e i)‖ₑ ^ 2 =
      ∫⁻ p, ‖traceFun χ s ν (e i) p‖ₑ ^ 2 := by
    rw [lp_enorm_sq]
    exact lintegral_congr_ae ((cutoffTrace_ae χ hs hν (e i)).mono fun p hp => by dsimp only; rw [hp])
  simp_rw [key, ← lintegral_tsum hmeas]
  let C := 2 * ν⁻¹ * cutoffConstant χ s
  have hi := (traceWeight_integrable hs).const_mul C
  refine lt_of_le_of_lt (lintegral_mono (g := fun p => ENNReal.ofReal (C * traceWeight s p)) ?_)
    hi.lintegral_lt_top
  intro p
  dsimp only
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), traceFun_norm_sq χ s ν hν.le]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  calc _ ≤ (ν * ‖angularScale • p‖ ^ 2)⁻¹ *
        (2 * (cutoffConstant χ s * (1 + ‖angularScale • p‖ ^ 2) ^ (-s))) :=
      mul_le_mul_of_nonneg_left (sum_sq_cutoffEvaluation e χ (by linarith) F p) (by positivity)
    _ = _ := by unfold C traceWeight; rw [mul_inv]; ring

theorem hasSum_inner_sq {ι : Type*} (e : HilbertBasis ι ℝ Frequency) (x : Frequency) :
    HasSum (fun i => ⟪x, e i⟫ ^ 2) (‖x‖ ^ 2) := by
  have h := e.hasSum_inner_mul_inner x x
  simpa only [real_inner_self_eq_norm_sq, ← real_inner_comm x, sq] using h

private theorem enorm_sq_eq_tsum_inner {ι : Type*} (e : HilbertBasis ι ℝ Frequency)
    (x : Frequency) : ‖x‖ₑ ^ 2 = ∑' i, ENNReal.ofReal (⟪x, e i⟫ ^ 2) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hasSum_inner_sq e x).summable,
    (hasSum_inner_sq e x).tsum_eq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The covariance factor's adjoint has square-summable images of the basis vectors. -/
theorem summable_sq_cutoffTrace_adjoint {ι : Type*} [Countable ι]
    (e : HilbertBasis ι ℝ Frequency) (χ : Cutoff) {s ν : ℝ} (hs : 1 < s) (hν : 0 < ν) :
    Summable fun i => ‖(cutoffTrace χ hs hν).adjoint (e i)‖ ^ 2 := by
  let A := cutoffTrace χ hs hν
  have htrace : ∑' i, ‖A.adjoint (e i)‖ₑ ^ 2 = ∑' i, ‖A (e i)‖ₑ ^ 2 := by
    calc ∑' i, ‖A.adjoint (e i)‖ₑ ^ 2
        = ∑' i, ∑' j, ENNReal.ofReal (⟪e i, A (e j)⟫ ^ 2) := by
          simp_rw [enorm_sq_eq_tsum_inner e, ContinuousLinearMap.adjoint_inner_left]
      _ = ∑' j, ∑' i, ENNReal.ofReal (⟪e i, A (e j)⟫ ^ 2) := ENNReal.tsum_comm
      _ = ∑' j, ‖A (e j)‖ₑ ^ 2 := by
        refine tsum_congr fun j => ?_
        rw [enorm_sq_eq_tsum_inner e]
        exact tsum_congr fun i => by rw [real_inner_comm]
  have h : ∑' i, ‖A.adjoint (e i)‖ₑ ^ 2 ≠ ⊤ :=
    htrace.trans_lt (tsum_sq_cutoffTrace_lt_top e χ hs hν) |>.ne
  have hcoe (i : ι) : ‖A.adjoint (e i)‖ₑ ^ 2 =
      ((‖A.adjoint (e i)‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) := by simp [enorm]
  simp_rw [hcoe] at h
  rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe] at h
  simpa using h

end Phi44.Proofs.GFF
