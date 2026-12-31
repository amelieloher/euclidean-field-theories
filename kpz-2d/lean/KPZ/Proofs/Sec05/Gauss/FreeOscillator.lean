module

public import KPZ.Proofs.Sec05.Gauss.OscillatorForm
public import KPZ.Proofs.Sec05.Gauss.GaussianIBP
public import KPZ.Proofs.Sec05.Gauss.SpectralGap
import KPZ.Proofs.Foundations.EhrhardLimit.Lib.Gaussian.GaussianPolynomial

/-!
The free oscillator identities and its gap above the Gaussian wave.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff RealInnerProductSpace

namespace KPZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A polynomial growth bound guarantees actual integrability against the Gaussian. -/
public theorem gauss_integrable_of_growth {F : Type*} [NormedAddCommGroup F] {f : E → F}
    (hf : AEStronglyMeasurable f (stdGaussian E)) {C : ℝ} (N : ℕ)
    (_hC : 0 ≤ C) (h : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ N) :
    Integrable f (stdGaussian E) := by
  have H := (Ehrhard.Gaussian.memLp_one_add_norm_pow_of_gaussian
    (μ := stdGaussian E) N).const_mul C
  have H' := H.integrable (by norm_num)
  exact H'.mono' hf (ae_of_all _ h)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gauss_free_divergence_id (x : E) :
    gaussDivergence (fun y : E => y) x = (Module.finrank ℝ E : ℝ) := by
  unfold gaussDivergence
  change LinearMap.trace ℝ E (fderiv ℝ id x).toLinearMap = _
  rw [fderiv_id]
  exact LinearMap.trace_id ℝ E

/-- Gaussian integration by parts for the radial vector field multiplied by a bounded test. -/
public theorem gauss_radial_ibp {p : E → ℝ} (hp : ContDiff ℝ 1 p)
    {K : ℝ} (hK : 0 ≤ K) (hp₀ : ∀ x, ‖p x‖ ≤ K) (hp₁ : ∀ x, ‖fderiv ℝ p x‖ ≤ K) :
    (∫ x, fderiv ℝ p x x ∂stdGaussian E) =
      ∫ x, (‖x‖ ^ 2 - (Module.finrank ℝ E : ℝ)) * p x ∂stdGaussian E := by
  let B (x : E) := p x • x
  let μ := stdGaussian E
  let d := (Module.finrank ℝ E : ℝ)
  have hc : ContDiff ℝ 1 B := hp.smul contDiff_id
  have hd := hp.differentiable one_ne_zero
  have he (x : E) : ‖B x‖ ≤ K * ‖x‖ := by
    dsimp only [B]
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hp₀ x) (norm_nonneg _)
  have hf (x : E) : ‖fderiv ℝ B x‖ ≤ K * (1 + ‖x‖) := by
    rw [show fderiv ℝ B x = p x • ContinuousLinearMap.id ℝ E +
      (fderiv ℝ p x).smulRight x from
      ((hd x).hasFDerivAt.smul (hasFDerivAt_id x)).fderiv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, mul_add, mul_one]
    exact add_le_add
      ((mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans (hp₀ x))
      (mul_le_mul_of_nonneg_right (hp₁ x) (norm_nonneg _))
  have hi : Integrable B μ := gauss_integrable_of_growth hc.continuous.aestronglyMeasurable 1 hK
    (fun x => (he x).trans (by rw [pow_one, mul_add, mul_one]; linarith))
  have hj : Integrable (fderiv ℝ B) μ :=
    gauss_integrable_of_growth (hc.continuous_fderiv one_ne_zero).aestronglyMeasurable 1 hK
      (fun x => by simpa only [pow_one] using hf x)
  have hk : Integrable (fun x => ‖x‖ * ‖B x‖) μ :=
    gauss_integrable_of_growth (continuous_norm.mul hc.continuous.norm).aestronglyMeasurable 2 hK
      (fun x => by
        rw [Real.norm_of_nonneg (by positivity)]
        have H := mul_le_mul_of_nonneg_left (he x) (norm_nonneg x)
        have J := mul_nonneg hK (show 0 ≤ 1 + 2 * ‖x‖ by positivity)
        nlinarith only [H, J])
  have H := gauss_integral_divergence (hc.differentiable one_ne_zero) hi hj hk
  have hdiv (x : E) : gaussDivergence B x = d * p x + fderiv ℝ p x x := by
    dsimp only [B]
    rw [gauss_divergence_smul (B := fun y : E => y) differentiableAt_id (hd x), gauss_free_divergence_id, mul_comm (p x)]
  have he' (x : E) : inner ℝ x (B x) = ‖x‖ ^ 2 * p x := by
    dsimp only [B]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, mul_comm]
  have hi₀ : Integrable (fun x => d * p x) μ :=
    (gauss_integrable_of_growth hp.continuous.aestronglyMeasurable 0 hK
      (fun x => by simpa only [pow_zero, mul_one] using hp₀ x)).const_mul _
  have hi₁ : Integrable (fun x => fderiv ℝ p x x) μ :=
    gauss_integrable_of_growth ((hp.continuous_fderiv one_ne_zero).clm_apply
      continuous_id).aestronglyMeasurable 1 hK (fun x => by
        rw [pow_one]
        exact ((fderiv ℝ p x).le_opNorm x).trans
          (mul_le_mul (hp₁ x) (by linarith) (norm_nonneg _) hK))
  have hi₂ : Integrable (fun x => ‖x‖ ^ 2 * p x) μ :=
    gauss_integrable_of_growth ((continuous_norm.pow 2).mul hp.continuous).aestronglyMeasurable 2 hK
      (fun x => by
        rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), mul_comm K]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2)
          (hp₀ x) (norm_nonneg _) (sq_nonneg _))
  simp_rw [hdiv, he'] at H
  rw [integral_add hi₀ hi₁] at H
  change (∫ x, fderiv ℝ p x x ∂μ) = ∫ x, (‖x‖ ^ 2 - d) * p x ∂μ
  simp_rw [sub_mul]
  rw [integral_sub hi₂ hi₀]
  linarith only [H]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gauss_wave_mul_gradient {p : E → ℝ} (hp : Differentiable ℝ p) (x : E) :
    gradient (fun y => gaussWave E y * p y) x =
      gaussWave E x • (gradient p x - (p x / 2) • x) := by
  have H : gradient (fun y => gaussWave E y * p y) x =
      gaussWave E x • gradient p x + p x • gradient (gaussWave E) x := by
    apply (InnerProductSpace.toDual ℝ E).injective
    simp only [toDual_gradient, map_add, map_smul]
    exact fderiv_fun_mul ((gauss_wave_smooth (E := E)).differentiable (by simp) x) (hp x)
  rw [H, gauss_wave_gradient, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

/-- Energy integrability and the exact square completion for a Gaussian-weighted test. -/
public theorem gauss_free_oscillator {p : E → ℝ} (hp : ContDiff ℝ 1 p)
    {K : ℝ} (hK : 0 ≤ K) (hp₀ : ∀ x, ‖p x‖ ≤ K) (hp₁ : ∀ x, ‖fderiv ℝ p x‖ ≤ K) :
    let μ := stdGaussian E
    let g (x : E) := gaussWave E x * p x
    let d := (Module.finrank ℝ E : ℝ) / 2
    Integrable (fun x => g x ^ 2) ∧ Integrable (fun x => ‖fderiv ℝ g x‖ ^ 2) ∧
      Integrable (fun x => ‖x‖ ^ 2 * g x ^ 2) ∧
      (∫ x, g x ^ 2) = (∫ x, p x ^ 2 ∂μ) ∧
      gaussOscillatorEnergy (fun _ => 1) g =
        d * (∫ x, g x ^ 2) + ∫ x, ‖fderiv ℝ p x‖ ^ 2 ∂μ := by
  dsimp only
  let φ := gaussWave E
  let g (x : E) := φ x * p x
  let μ := stdGaussian E
  let d := (Module.finrank ℝ E : ℝ)
  have hd := hp.differentiable one_ne_zero
  have hg (x : E) : gradient g x = φ x • (gradient p x - (p x / 2) • x) :=
    gauss_wave_mul_gradient hd x
  have hnorm (f : E → ℝ) (x : E) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
    rw [← toDual_gradient, (InnerProductSpace.toDual ℝ E).norm_map]
  have hs (x : E) : ‖fderiv ℝ g x‖ ^ 2 =
      φ x ^ 2 * (‖fderiv ℝ p x‖ ^ 2 + ‖x‖ ^ 2 / 4 * p x ^ 2 -
        p x * fderiv ℝ p x x) := by
    rw [← hnorm, hg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, inner_gradient_left, hnorm]
    ring
  have h₀ : Integrable (fun x => p x ^ 2) μ :=
    gauss_integrable_of_growth (hp.continuous.pow 2).aestronglyMeasurable 0 (sq_nonneg K)
      (fun x => by simpa only [norm_pow, pow_zero, mul_one] using
        pow_le_pow_left₀ (norm_nonneg _) (hp₀ x) 2)
  have h₁ : Integrable (fun x => ‖fderiv ℝ p x‖ ^ 2) μ :=
    gauss_integrable_of_growth ((hp.continuous_fderiv one_ne_zero).norm.pow 2).aestronglyMeasurable
      0 (sq_nonneg K) (fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _), pow_zero, mul_one]
        exact pow_le_pow_left₀ (norm_nonneg _) (hp₁ x) 2)
  have h₂ : Integrable (fun x => ‖x‖ ^ 2 * p x ^ 2) μ :=
    gauss_integrable_of_growth ((continuous_norm.pow 2).mul (hp.continuous.pow 2)).aestronglyMeasurable
      2 (sq_nonneg K) (fun x => by
        rw [Real.norm_of_nonneg (by positivity), mul_comm (K ^ 2)]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2)
          (by simpa only [Real.norm_eq_abs, sq_abs] using
            pow_le_pow_left₀ (norm_nonneg _) (hp₀ x) 2) (sq_nonneg _) (sq_nonneg _))
  let P (x : E) := p x ^ 2
  have hP (x : E) : fderiv ℝ P x = (2 * p x) • fderiv ℝ p x := by
    dsimp only [P]
    rw [((hd x).hasFDerivAt.pow 2).fderiv]
    norm_num [two_nsmul, ← add_smul, two_mul]
  have hP₀ (x : E) : ‖P x‖ ≤ 2 * K ^ 2 := by
    dsimp only [P]
    rw [norm_pow]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (hp₀ x) 2, sq_nonneg K]
  have hP₁ (x : E) : ‖fderiv ℝ P x‖ ≤ 2 * K ^ 2 := by
    rw [hP, norm_smul, norm_mul, show ‖(2 : ℝ)‖ = 2 by norm_num, mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hp₀ x) (hp₁ x) (norm_nonneg _) hK) (by norm_num)
  have hiP : Integrable (fun x => p x * fderiv ℝ p x x) μ :=
    gauss_integrable_of_growth (hp.continuous.mul ((hp.continuous_fderiv one_ne_zero).clm_apply
      continuous_id)).aestronglyMeasurable 1 (sq_nonneg K) (fun x => by
        rw [norm_mul, pow_one]
        have H := mul_le_mul (hp₀ x) (((fderiv ℝ p x).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (hp₁ x) (norm_nonneg _))) (norm_nonneg _) hK
        have J := sq_nonneg K
        nlinarith only [H, J])
  have H := gauss_radial_ibp (hp.pow 2) (by positivity : 0 ≤ 2 * K ^ 2) hP₀ hP₁
  have he (x : E) : fderiv ℝ P x x = 2 * (p x * fderiv ℝ p x x) := by
    rw [hP, smul_apply, smul_eq_mul, mul_assoc]
  change (∫ x, fderiv ℝ P x x ∂μ) = ∫ x, (‖x‖ ^ 2 - d) * p x ^ 2 ∂μ at H
  simp_rw [he, sub_mul, integral_const_mul] at H
  rw [integral_sub h₂ (h₀.const_mul d), integral_const_mul] at H
  have hk : Integrable (fun x => ‖fderiv ℝ g x‖ ^ 2) := by
    simp_rw [hs]
    have hI : Integrable (fun x => ‖x‖ ^ 2 / 4 * p x ^ 2) μ :=
      (h₂.const_mul (1 / 4)).congr (ae_of_all _ fun _ => by ring)
    exact KPZ.gauss_weight_integrable ((h₁.add hI).sub hiP)
  have hG : Integrable (fun x => ‖x‖ ^ 2 * g x ^ 2) :=
    (KPZ.gauss_weight_integrable h₂).congr (ae_of_all _ fun x => by dsimp only [g, φ]; ring)
  refine ⟨(KPZ.gauss_weight_integrable h₀).congr (ae_of_all _ fun x => by dsimp only [g, φ]; ring),
    hk, hG, ?_, ?_⟩
  · rw [gauss_wave_integral (fun x => p x ^ 2)]
    exact integral_congr_ae (ae_of_all _ fun x => by dsimp only [g, φ]; ring)
  · change gaussOscillatorEnergy (fun _ => 1) g = _
    have he' (x : E) : ‖gradient g x‖ ^ 2 + ‖x‖ ^ 2 / 4 * g x ^ 2 =
        φ x ^ 2 * (‖fderiv ℝ p x‖ ^ 2 + (1 / 2) * (‖x‖ ^ 2 * p x ^ 2) -
          p x * fderiv ℝ p x x) := by rw [hnorm, hs]; dsimp only [g]; ring
    simp only [gaussOscillatorEnergy, one_pow, one_mul, he']
    rw [← gauss_wave_integral]
    change (∫ x, ‖fderiv ℝ p x‖ ^ 2 + (1 / 2 : ℝ) * (‖x‖ ^ 2 * p x ^ 2) -
      p x * fderiv ℝ p x x ∂μ) = d / 2 * (∫ x, g x ^ 2) + ∫ x, ‖fderiv ℝ p x‖ ^ 2 ∂μ
    have hI : Integrable (fun x => ‖fderiv ℝ p x‖ ^ 2 + (1 / 2 : ℝ) * (‖x‖ ^ 2 * p x ^ 2)) μ :=
      h₁.add (h₂.const_mul (1 / 2))
    rw [integral_sub hI hiP, integral_add h₁ (h₂.const_mul (1 / 2)), integral_const_mul]
    have eqnorm : (∫ x, g x ^ 2) = ∫ x, p x ^ 2 ∂μ := by
      rw [gauss_wave_integral]
      exact integral_congr_ae (ae_of_all _ fun x => by dsimp only [g, φ]; ring)
    rw [eqnorm]
    linarith only [H]

end KPZ
