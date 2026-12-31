module

import KPZ.Proofs.Sec05.Gauss.GroundState
public import KPZ.Proofs.Sec05.Gauss.FormTests
public import KPZ.Proofs.Sec05.Gauss.DivergenceCutoff
import KPZ.Proofs.Sec05.Gauss.GaussianMomentBounds

/-!
Step 4: evaluate the oscillator form at the Gaussian wave and control the
error from replacing one disk product by one.
-/

open Filter MeasureTheory ProbabilityTheory Laplacian
open scoped ENNReal ContDiff RealInnerProductSpace

namespace KPZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem gauss_reference_diagonal {M A : E → ℝ} (hM : ContDiff ℝ 1 M)
    (hA : Continuous A) {H : ℝ} (hH : 0 ≤ H) (hMb : ∀ x, ‖M x‖ ≤ H)
    (hAb : ∀ x, ‖A x‖ ≤ H) (hDb : ∀ x, ‖gradient M x‖ ≤ H) :
    gaussOscillatorForm M A (gaussWave E) (gaussWave E) =
      ∫ x, M x * (inner ℝ x (gradient M x) - A x * M x) ∂stdGaussian E := by
  let μ := stdGaussian E
  let φ := gaussWave E
  let d := (Module.finrank ℝ E : ℝ)
  let F (x : E) := inner ℝ x (gradient M x)
  have hF : Continuous F := continuous_id.inner (KPZ.gauss_gradient_continuous hM)
  have hFb (x : E) : ‖F x‖ ≤ H * ‖x‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_comm H]
    exact mul_le_mul_of_nonneg_left (hDb x) (norm_nonneg _)
  let p (x : E) := M x ^ 2
  have hp (x : E) : fderiv ℝ p x = (2 * M x) • fderiv ℝ M x := by
    dsimp only [p]
    rw [((hM.differentiable one_ne_zero x).hasFDerivAt.pow 2).fderiv]
    norm_num [two_nsmul, ← add_smul, two_mul]
  have hp₀ (x : E) : ‖p x‖ ≤ 2 * H ^ 2 := by
    dsimp only [p]
    rw [norm_pow]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (hMb x) 2, sq_nonneg H]
  have hp₁ (x : E) : ‖fderiv ℝ p x‖ ≤ 2 * H ^ 2 := by
    rw [hp, norm_smul, norm_mul, show ‖(2 : ℝ)‖ = 2 by norm_num, mul_assoc, sq,
      ← gauss_gradient_norm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hMb x) (hDb x) (norm_nonneg _) hH) (by norm_num)
  have hr := gauss_radial_ibp (hM.pow 2) (by positivity : 0 ≤ 2 * H ^ 2) hp₀ hp₁
  have hr' (x : E) : fderiv ℝ p x x = 2 * (M x * F x) := by
    dsimp only [F]
    rw [hp, smul_apply, smul_eq_mul, ← inner_gradient_left, real_inner_comm (gradient M x) x,
      mul_assoc]
  change (∫ x, fderiv ℝ p x x ∂μ) = ∫ x, (‖x‖ ^ 2 - d) * M x ^ 2 ∂μ at hr
  simp_rw [hr', integral_const_mul] at hr
  have hI : Integrable (fun x => M x * F x) μ :=
    gauss_integrable_of_growth (hM.continuous.mul hF).aestronglyMeasurable 1 (sq_nonneg H)
      (fun x => by
        rw [norm_mul, pow_one]
        have HH := mul_le_mul (hMb x) (hFb x) (norm_nonneg _) hH
        nlinarith only [HH, sq_nonneg H])
  have hJ : Integrable (fun x => A x * M x ^ 2) μ :=
    gauss_integrable_of_growth (hA.mul (hM.continuous.pow 2)).aestronglyMeasurable 0
      (pow_nonneg hH 3) (fun x => by
        rw [norm_mul, norm_pow, pow_zero, mul_one, show H ^ 3 = H * H ^ 2 by ring]
        exact mul_le_mul (hAb x) (pow_le_pow_left₀ (norm_nonneg _) (hMb x) 2) (sq_nonneg _) hH)
  have hR : Integrable (fun x => (‖x‖ ^ 2 - d) * M x ^ 2) μ := by
    have hd : 0 ≤ d := by dsimp only [d]; positivity
    refine gauss_integrable_of_growth (((continuous_norm.pow 2).sub continuous_const).mul
      (hM.continuous.pow 2)).aestronglyMeasurable 2
      (C := (1 + d) * H ^ 2) (by positivity) ?_
    intro x
    rw [norm_mul, norm_pow]
    have hb : ‖‖x‖ ^ 2 - d‖ ≤ (1 + d) * (1 + ‖x‖) ^ 2 := by
      have HH := norm_sub_le (‖x‖ ^ 2) d
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hd] at HH
      have g₁ := mul_nonneg hd (sq_nonneg (‖x‖))
      have g₂ := mul_nonneg (by positivity : 0 ≤ 1 + d) (norm_nonneg x)
      nlinarith only [HH, g₁, g₂]
    exact (mul_le_mul hb (pow_le_pow_left₀ (norm_nonneg _) (hMb x) 2)
      (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have hwave (x : E) : ‖gradient φ x‖ ^ 2 = φ x ^ 2 * ‖x‖ ^ 2 / 4 := by
    rw [gauss_wave_gradient, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have he (x : E) : M x ^ 2 * (inner ℝ (gradient φ x) (gradient φ x) +
        (‖x‖ ^ 2 / 4 - d / 2 - A x) * φ x * φ x) =
      φ x ^ 2 * ((1 / 2) * ((‖x‖ ^ 2 - d) * M x ^ 2) - A x * M x ^ 2) := by
    rw [real_inner_self_eq_norm_sq, hwave]
    ring
  change (∫ x, M x ^ 2 * (inner ℝ (gradient φ x) (gradient φ x) +
        (‖x‖ ^ 2 / 4 - d / 2 - A x) * φ x * φ x)) = ∫ x, M x * (F x - A x * M x) ∂μ
  simp_rw [he]
  rw [← gauss_wave_integral]
  have he' : (∫ x, M x * (F x - A x * M x) ∂μ) = ∫ x, M x * F x - A x * M x ^ 2 ∂μ :=
    integral_congr_ae (ae_of_all _ fun _ => by ring)
  rw [he', integral_sub hI hJ, integral_sub (hR.const_mul (1 / 2)) hJ, integral_const_mul]
  linarith only [hr]

/-- At fixed parameters, after dropping the left product, the Gaussian
generator integrates to zero. A weighted moment bounds the resulting error. -/
public theorem gauss_reference_upper {M A V R : E → ℝ} {H b : ℝ}
    (hH : 0 ≤ H) (_hb : 0 ≤ b) (hM : ContDiff ℝ 2 M) (hA : Continuous A)
    (hV : Continuous V) (hMb : ∀ x, ‖M x‖ ≤ H) (hAb : ∀ x, ‖A x‖ ≤ H)
    (hVb : ∀ x, ‖V x‖ ≤ H) (hDb : ∀ x, ‖gradient M x‖ ≤ H)
    (hM₀ : ∀ x, 1 ≤ M x)
    (hResidual : ∀ x, Δ M x + 2 * V x * M x = A x * M x)
    (hR : Integrable R (stdGaussian E))
    (hErr : ∀ x, |inner ℝ x (gradient M x) - A x * M x| * (M x - 1) ≤ b * R x) :
    -gaussOscillatorForm M A (gaussWave E) (gaussWave E) ≤
      2 * (∫ x, V x * M x ∂stdGaussian E) + b * ∫ x, R x ∂stdGaussian E := by
  let μ := stdGaussian E
  let F (x : E) := inner ℝ x (gradient M x)
  let G (x : E) := F x - A x * M x
  have hc : ContDiff ℝ 1 (gradient M) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hM.fderiv_right (by norm_num))
  have h₁ : ContDiff ℝ 1 M := hM.of_le (by norm_num)
  have hF : Continuous F := continuous_id.inner hc.continuous
  have hFb (x : E) : ‖F x‖ ≤ H * (1 + ‖x‖) := by
    refine (norm_inner_le_norm _ _).trans ?_
    have H' := mul_le_mul_of_nonneg_left (hDb x) (norm_nonneg x)
    linarith only [H', hH]
  have hFi : Integrable F μ := gauss_integrable_of_growth hF.aestronglyMeasurable 1 hH
    (fun x => by simpa only [pow_one] using hFb x)
  have hv : Integrable (fun x => V x * M x) μ :=
    gauss_integrable_of_growth (hV.mul hM.continuous).aestronglyMeasurable 0 (sq_nonneg H)
      (fun x => by
        rw [norm_mul, pow_zero, mul_one, sq]
        exact mul_le_mul (hVb x) (hMb x) (norm_nonneg _) hH)
  have ha : Integrable (fun x => A x * M x) μ :=
    gauss_integrable_of_growth (hA.mul hM.continuous).aestronglyMeasurable 0 (sq_nonneg H)
      (fun x => by
        rw [norm_mul, pow_zero, mul_one, sq]
        exact mul_le_mul (hAb x) (hMb x) (norm_nonneg _) hH)
  have hG : Integrable G μ := hFi.sub ha
  have hgrad : Integrable (gradient M) μ :=
    gauss_integrable_of_growth hc.continuous.aestronglyMeasurable 0 hH
      (fun x => by simpa only [pow_zero, mul_one] using hDb x)
  have he (x : E) : gaussDivergence (gradient M) x = A x * M x - 2 * (V x * M x) := by
    rw [← gauss_laplacian_eq_divergence hM]
    linarith only [hResidual x]
  have hi : Integrable (gaussDivergence (gradient M)) μ :=
    (ha.sub (hv.const_mul 2)).congr (ae_of_all _ fun x => (he x).symm)
  have hmean := gauss_integral_divergence_cutoff hc hgrad hi hFi
  change (∫ x, gaussDivergence (gradient M) x ∂μ) = ∫ x, F x ∂μ at hmean
  simp_rw [he] at hmean
  rw [integral_sub ha (hv.const_mul 2), integral_const_mul] at hmean
  have hGint : (∫ x, G x ∂μ) = -2 * ∫ x, V x * M x ∂μ := by
    change (∫ x, F x - A x * M x ∂μ) = _
    rw [integral_sub hFi ha]
    linarith only [hmean]
  have hQ := gauss_reference_diagonal h₁ hA hH hMb hAb hDb
  have hErrInt : Integrable (fun x => (M x - 1) * G x) μ := by
    refine (hR.const_mul b).mono' ((hM.continuous.sub continuous_const).aestronglyMeasurable.mul
      hG.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    change ‖(M x - 1) * G x‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr (hM₀ x)), Real.norm_eq_abs, mul_comm]
    exact hErr x
  have hErr' (x : E) : -((M x - 1) * G x) ≤ b * R x := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hM₀ x)), mul_comm]
    exact hErr x
  have hErrBound := integral_mono hErrInt.neg (hR.const_mul b) hErr'
  change (∫ x, -((M x - 1) * G x) ∂μ) ≤ ∫ x, b * R x ∂μ at hErrBound
  rw [integral_neg, integral_const_mul] at hErrBound
  have hEq : gaussOscillatorForm M A (gaussWave E) (gaussWave E) =
      (∫ x, G x ∂μ) + ∫ x, (M x - 1) * G x ∂μ := by
    rw [hQ, ← integral_add hG hErrInt]
    exact integral_congr_ae (ae_of_all _ fun x => by change M x * G x = _; ring)
  rw [hEq, hGint]
  linarith only [hErrBound]

end KPZ
