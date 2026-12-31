module

public import KPZ.Defs.MatrixMeasurements
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import KPZ.Proofs.Sec07.Covariance.Spectrum

/-! Angular Fourier transforms of the cutoff and the planar heat kernel. -/

open MeasureTheory
open scoped FourierTransform InnerProductSpace SchwartzMap

namespace KPZ.Foundations.LinearField

/-- The angular Fourier character on the plane. -/
@[expose] public noncomputable def character (k x : Plane) : ℂ :=
  Complex.exp ((⟪k, x⟫_ℝ : ℂ) * Complex.I)

public theorem norm_character (k x : Plane) : ‖character k x‖ = 1 := by
  simp [character, Complex.norm_exp, Complex.mul_re]

public theorem character_add_right (k x y : Plane) :
    character k (x + y) = character k x * character k y := by
  simp only [character, inner_add_right, Complex.ofReal_add, add_mul, Complex.exp_add]

public theorem character_neg_left (k x : Plane) :
    character (-k) x = star (character k x) := by
  change _ = (starRingEnd ℂ) _
  rw [character, character, ← Complex.exp_conj]
  simp [inner_neg_left]

public theorem character_sub (k x y : Plane) :
    character k (x - y) = character k x * character (-k) y := by
  rw [sub_eq_add_neg, character_add_right]
  simp only [character, inner_neg_right, inner_neg_left]

public theorem continuous_character (k : Plane) : Continuous (character k) := by
  unfold character
  fun_prop

public theorem fourier_angular (f : Plane → ℝ) (k : Plane) :
    𝓕 (fun x => (f x : ℂ)) ((2 * Real.pi)⁻¹ • k) =
      ∫ x, (f x : ℂ) * character (-k) x := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul, mul_comm (Complex.exp _) (f x : ℂ)]
  congr 2
  rw [inner_smul_right, inner_neg_left, real_inner_comm x k]
  congr 2
  field_simp [Real.pi_ne_zero]

private theorem character_re (k x : Plane) :
    (character k x).re = Real.cos ⟪k, x⟫_ℝ := by
  rw [character, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

private theorem character_im (k x : Plane) :
    (character k x).im = Real.sin ⟪k, x⟫_ℝ := by
  rw [character, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one]

public theorem mollifier_transform (η : Mollifier) (k : Plane) :
    𝓕 (fun x => (η x : ℂ)) ((2 * Real.pi)⁻¹ • k) = (cosineTransform η k : ℂ) := by
  rw [fourier_angular]
  let f : Plane → ℂ := fun x => (η x : ℂ) * character (-k) x
  have hf : Integrable f := by
    refine (η.contDiff.continuous.integrable_of_hasCompactSupport
      (KPZ.Covariance.mollifierCompact η)).mono'
      ((Complex.continuous_ofReal.comp η.contDiff.continuous).mul
        (continuous_character (-k))).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by
      simp [f, norm_character, Real.norm_of_nonneg (η.nonneg x)]
  apply Complex.ext
  · change Complex.reCLM (∫ x, f x) = cosineTransform η k
    rw [← Complex.reCLM.integral_comp_comm hf]
    apply integral_congr_ae
    filter_upwards with x
    simp [f, character_re, inner_neg_left, Complex.mul_re]
  · change Complex.imCLM (∫ x, f x) = 0
    rw [← Complex.imCLM.integral_comp_comm hf]
    let g : Plane → ℝ := fun x => (f x).im
    change (∫ x, g x) = 0
    have hg : (fun x => g (-x)) = fun x => -g x := by
      funext x
      have he := η.radial (-x) x (norm_neg x)
      simp [g, f, character_im, inner_neg_right, Complex.mul_im, he]
    have hi := (Measure.measurePreserving_neg (volume : Measure Plane)).integral_comp
      (Homeomorph.neg Plane).measurableEmbedding g
    rw [hg, integral_neg] at hi
    linarith

/-- The multiplier of the heat kernel of one half the Laplacian. -/
public theorem heat_transform {s : ℝ} (hs : 0 < s) (k : Plane) :
    (∫ x, (heatKernel s x : ℂ) * character (-k) x) =
      (Real.exp (-s * ‖k‖ ^ 2 / 2) : ℂ) := by
  let b : ℝ := (2 * s)⁻¹
  have hb : 0 < b := by dsimp only [b]; positivity
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Plane)
    (b := (b : ℂ)) (show 0 < (b : ℂ).re from hb) (-Complex.I) k
  have hfun (x : Plane) :
      (heatKernel s x : ℂ) * character (-k) x =
        ((2 * Real.pi * s)⁻¹ : ℝ) *
          Complex.exp (-(b : ℂ) * ‖x‖ ^ 2 + -Complex.I * ⟪k, x⟫_ℝ) := by
    rw [heatKernel, Complex.ofReal_mul, Complex.ofReal_exp, character, mul_assoc, ← Complex.exp_add]
    congr 2
    rw [inner_neg_left]
    dsimp only [b]
    push_cast
    ring
  simp_rw [hfun]
  rw [integral_const_mul, h, finrank_euclideanSpace_fin]
  norm_num
  dsimp only [b]
  push_cast
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have he : -(‖k‖ : ℂ) ^ 2 / (4 * (2 * (s : ℂ))⁻¹) =
      -((s : ℂ) * (‖k‖ : ℂ) ^ 2) / 2 := by
    field_simp
    norm_num
  rw [he]
  field_simp

/-- The rapidly decaying transform of the spatial cutoff. -/
public theorem mollifier_transform_decay (η : Mollifier) {d : ℝ} (hd : d ≠ 0) (j : ℕ) :
    ∃ C : ℝ, ∀ k : Plane, ‖k‖ ^ j * |cosineTransform η (d • k)| ≤ C := by
  let f := (KPZ.Covariance.mollifierCompact η).toSchwartzMap η.contDiff
  let F : 𝓢(Plane, ℂ) := 𝓕 (SchwartzMap.postcompCLM Complex.ofRealCLM f)
  let a := (2 * Real.pi)⁻¹ * d
  have ha : a ≠ 0 := mul_ne_zero (inv_ne_zero (by positivity)) hd
  obtain ⟨C, hC⟩ := F.decay j 0
  refine ⟨|a|⁻¹ ^ j * C, fun k => ?_⟩
  have h := hC.2 (a • k)
  rw [norm_iteratedFDeriv_zero] at h
  change ‖a • k‖ ^ j * ‖𝓕 (fun x : Plane => (η x : ℂ)) (a • k)‖ ≤ C at h
  rw [show a • k = (2 * Real.pi)⁻¹ • (d • k) from mul_smul _ _ _,
    mollifier_transform, Complex.norm_real, Real.norm_eq_abs] at h
  -- Scale the polynomial weight after applying the Schwartz bound.
  rw [← mul_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_assoc] at h
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ |a|⁻¹ ^ j by positivity)
  rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (abs_ne_zero.mpr ha), one_pow, one_mul] at h'

public theorem character_add_left (k q x : Plane) :
    character (k + q) x = character k x * character q x := by
  simp only [character, inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add]

public theorem character_smul (a : ℝ) (k x : Plane) :
    character (a • k) x = character k (a • x) := by
  rw [character, character, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, mul_comm a]

public theorem cutoff_transform (η : Mollifier) {d : ℝ} (hd : 0 < d) (k : Plane) :
    (∫ x, (rescale d η x : ℂ) * character (-k) x) =
      (cosineTransform η (d • k) : ℂ) := by
  rw [← mollifier_transform, fourier_angular]
  let g : Plane → ℂ := fun y => (η y : ℂ) * character (-(d • k)) y
  have he (x : Plane) : (rescale d η x : ℂ) * character (-k) x =
      ((d ^ 2)⁻¹ : ℝ) * g (d⁻¹ • x) := by
    change (↑((d ^ 2)⁻¹ * η (d⁻¹ • x)) : ℂ) * character (-k) x = _
    rw [Complex.ofReal_mul, mul_assoc]
    congr 1
    dsimp only [g]
    rw [← smul_neg, character_smul, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  simp_rw [he]
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume g _ (hR := inv_nonneg.mpr hd.le),
    finrank_euclideanSpace_fin]
  simp only [inv_pow, inv_inv, Complex.real_smul]
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hd.ne')), one_mul]

end KPZ.Foundations.LinearField
