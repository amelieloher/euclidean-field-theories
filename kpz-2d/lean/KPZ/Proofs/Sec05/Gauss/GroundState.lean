module

public import KPZ.Proofs.Sec05.Gauss.Calculus
public import KPZ.Proofs.Sec05.Gauss.GaussianVolume
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
Ground-state identities from Step 3 of Lemma 5.5.
The quadratic expansion follows the proof for the ground state of the disk problem in
`KPZ.Proofs.DiskProblem.GroundState`.
-/

open Filter MeasureTheory ProbabilityTheory Laplacian
open scoped ENNReal ContDiff RealInnerProductSpace

namespace KPZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Positivity of the Gaussian ground state. -/
public theorem gauss_wave_pos (x : E) : 0 < gaussWave E x := by
  unfold gaussWave
  positivity

omit [FiniteDimensional ℝ E] in
/-- Smoothness of the Gaussian ground state. -/
public theorem gauss_wave_smooth : ContDiff ℝ ∞ (gaussWave E) := by
  unfold gaussWave
  exact contDiff_const.mul
    (show ContDiff ℝ ∞ (fun x : E => Real.exp (-‖x‖ ^ 2 / 4)) by
      have hd : ContDiff ℝ ∞ (fun x : E => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
      fun_prop)

public theorem gauss_wave_gradient (x : E) :
    gradient (gaussWave E) x = (-(gaussWave E x) / 2) • x := by
  let c := Real.sqrt ((Real.sqrt (2 * Real.pi))⁻¹ ^ Module.finrank ℝ E)
  have he : HasFDerivAt (fun y : E => -‖y‖ ^ 2 / 4) ((-1 / 2 : ℝ) • innerSL ℝ x) x := by
    have H := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-1 / 4 : ℝ)
    have h₁ : (fun y : E => (-1 / 4 : ℝ) * ‖y‖ ^ 2) = fun y => -‖y‖ ^ 2 / 4 :=
      funext (fun _ => by ring)
    rw [h₁, two_nsmul, ← two_smul ℝ, smul_smul] at H
    convert H using 1
    norm_num
  have H := he.exp.const_mul c
  have he' : c • Real.exp (-‖x‖ ^ 2 / 4) • (-1 / 2 : ℝ) • innerSL ℝ x =
      InnerProductSpace.toDual ℝ E ((-(gaussWave E x) / 2) • x) := by
    rw [map_smul, smul_smul, smul_smul]
    change _ • innerSL ℝ x = _ • innerSL ℝ x
    congr 1
    change c * Real.exp (-‖x‖ ^ 2 / 4) * (-1 / 2) =
      -(c * Real.exp (-‖x‖ ^ 2 / 4)) / 2
    ring
  rw [he'] at H
  exact (hasGradientAt_iff_hasFDerivAt.mpr H).gradient

/-- The Gaussian square root solves the harmonic oscillator equation. -/
public theorem gauss_wave_laplacian (x : E) :
    Δ (gaussWave E) x = (‖x‖ ^ 2 / 4 - (Module.finrank ℝ E : ℝ) / 2) * gaussWave E x := by
  rw [gauss_laplacian_eq_divergence ((contDiff_infty.mp gauss_wave_smooth) 2)]
  rw [show gradient (gaussWave E) = fun y => (-(gaussWave E y) / 2) • y from
    funext gauss_wave_gradient]
  have hw := (gauss_wave_smooth (E := E)).differentiable (by simp)
  have hD : gaussDivergence (fun y : E => y) x = (Module.finrank ℝ E : ℝ) := by
    unfold gaussDivergence
    change LinearMap.trace ℝ E (fderiv ℝ id x).toLinearMap = _
    rw [fderiv_id]
    exact LinearMap.trace_id ℝ E
  have hF : HasFDerivAt (fun y => -(gaussWave E y) / 2)
      ((-2⁻¹ : ℝ) • fderiv ℝ (gaussWave E) x) x := by
    have H := (hw x).hasFDerivAt.const_mul (-2⁻¹ : ℝ)
    have he : (fun y => (-2⁻¹ : ℝ) * gaussWave E y) = fun y => -(gaussWave E y) / 2 :=
      funext (fun _ => by ring)
    rwa [he] at H
  have hId : DifferentiableAt ℝ (fun y : E => y) x := differentiableAt_id
  rw [gauss_divergence_smul hId hF.differentiableAt, hD]
  rw [hF.fderiv, smul_apply, smul_eq_mul, ← inner_gradient_left, gauss_wave_gradient,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

public theorem gauss_gradient_compact {f : E → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (gradient f) :=
  (hf.fderiv ℝ).comp_left (map_zero (InnerProductSpace.toDual ℝ E).symm)

public theorem gauss_gradient_continuous {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

variable [MeasurableSpace E] [BorelSpace E]

private theorem gauss_integrable_gradient_inner {f g : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    Integrable (fun x => inner ℝ (gradient f x) (gradient g x)) := by
  refine ((gauss_gradient_continuous hf).inner (gauss_gradient_continuous hg)).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (gauss_gradient_compact hgc) ?_
  intro x hx
  by_contra hn
  apply hx
  change inner ℝ (gradient f x) (gradient g x) = 0
  rw [image_eq_zero_of_notMem_tsupport hn, inner_zero_right]

/-- Dividing out a smooth factor leaves the Dirichlet form and one Laplacian
term. The test function is compactly supported. -/
public theorem gauss_ground_state_dirichlet {a f : E → ℝ} (ha : ContDiff ℝ 2 a)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    (∫ x, ‖gradient (fun y => a y * f y) x‖ ^ 2) =
      (∫ x, a x ^ 2 * ‖gradient f x‖ ^ 2) - ∫ x, (a x * (f x * f x)) * Δ a x := by
  let ψ : E → ℝ := fun x => a x * (f x * f x)
  have ha₁ := ha.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have had := ha₁.differentiable one_ne_zero
  have hfd := hf.differentiable one_ne_zero
  have hψ : ContDiff ℝ 1 ψ := ha₁.mul (hf.mul hf)
  have hψc : HasCompactSupport ψ := (hfc.mul_left (f := f)).mul_left
  have he (x : E) : ‖gradient (fun y => a y * f y) x‖ ^ 2 =
      a x ^ 2 * ‖gradient f x‖ ^ 2 + inner ℝ (gradient a x) (gradient ψ x) := by
    rw [KPZ.gauss_gradient_mul (had x) (hfd x)]
    unfold ψ
    have hff : DifferentiableAt ℝ (fun y => f y * f y) x := (hfd x).mul (hfd x)
    rw [KPZ.gauss_gradient_mul (had x) hff,
      KPZ.gauss_gradient_mul (hfd x) (hfd x), norm_add_sq_real]
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm (gradient a x) (gradient f x)]
    ring
  have hI : Integrable (fun x => a x ^ 2 * ‖gradient f x‖ ^ 2) := by
    refine ((ha.continuous.pow 2).mul ((gauss_gradient_continuous hf).norm.pow 2)).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (gauss_gradient_compact hfc) ?_
    intro x hx
    by_contra hn
    apply hx
    change a x ^ 2 * ‖gradient f x‖ ^ 2 = 0
    rw [image_eq_zero_of_notMem_tsupport hn, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
  simp_rw [he]
  rw [integral_add hI (gauss_integrable_gradient_inner ha₁ hψ hψc)]
  change _ = (∫ x, a x ^ 2 * ‖gradient f x‖ ^ 2) - ∫ x, ψ x * Δ a x
  rw [eq_neg_of_add_eq_zero_right (show (∫ x, ψ x * Δ a x) +
      (∫ x, inner ℝ (gradient a x) (gradient ψ x)) = 0 by
        rw [gauss_integral_laplacian_mul ha hψ hψc, neg_add_cancel]), sub_eq_add_neg]

/-- Reweight real integrals by the square of the Gaussian wave. -/
public theorem gauss_wave_integral (g : E → ℝ) :
    (∫ x, g x ∂stdGaussian E) = ∫ x, gaussWave E x ^ 2 * g x := by
  have hm : Measurable (fun x : E => ENNReal.ofReal (gaussWave E x ^ 2)) :=
    ENNReal.measurable_ofReal.comp (gauss_wave_smooth.continuous.pow 2).measurable
  rw [gauss_volume_density, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) g]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]

end KPZ
