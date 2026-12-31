module

public import KPZ.Proofs.Sec05.Gauss.GroundState
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
The oscillator form and the exact ground-state transformation on smooth tests.
-/

open Filter MeasureTheory ProbabilityTheory Laplacian
open scoped ENNReal ContDiff RealInnerProductSpace

namespace KPZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The nonnegative part of the weighted oscillator energy. -/
@[expose] public noncomputable def gaussOscillatorEnergy (M g : E → ℝ) : ℝ :=
  ∫ x, M x ^ 2 * (‖gradient g x‖ ^ 2 + ‖x‖ ^ 2 / 4 * g x ^ 2)

/-- Bilinear form after conjugation by the Gaussian square root and the disk product. -/
@[expose] public noncomputable def gaussOscillatorForm (M A g h : E → ℝ) : ℝ :=
  ∫ x, M x ^ 2 * (inner ℝ (gradient g x) (gradient h x) +
    (‖x‖ ^ 2 / 4 - (Module.finrank ℝ E : ℝ) / 2 - A x) * g x * h x)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gauss_hcompact_mul_left {f g : E → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (fun x => f x * g x) := hg.mul_left

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gauss_hcompact_sq {f : E → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => f x ^ 2) := by
  refine HasCompactSupport.of_support_subset_isCompact hf ?_
  intro x hx
  by_contra hn
  apply hx
  change f x ^ 2 = 0
  rw [image_eq_zero_of_notMem_tsupport hn, zero_pow (by decide : 2 ≠ 0)]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gauss_laplacian_cont {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (Δ f) := by
  let b := stdOrthonormalBasis ℝ E
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  exact continuous_finsetSum _ fun i _ =>
    (continuous_eval_const ![b i, b i]).comp (hf.continuous_iteratedFDeriv (by norm_num))

private theorem gauss_integrable_kinetic {M g : E → ℝ} (hM : Continuous M)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    Integrable (fun x => M x ^ 2 * ‖gradient g x‖ ^ 2) := by
  have h₁ : HasCompactSupport (fun x => ‖gradient g x‖) :=
    (KPZ.gauss_gradient_compact hc).norm
  have h₂ : HasCompactSupport (fun x => ‖gradient g x‖ ^ 2) := gauss_hcompact_sq h₁
  exact ((hM.pow 2).mul ((gauss_gradient_continuous hg).norm.pow 2)).integrable_of_hasCompactSupport
    (gauss_hcompact_mul_left h₂)

private theorem gauss_integrable_interaction {M V g : E → ℝ} (hM : Continuous M)
    (hV : Continuous V) (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun x => M x ^ 2 * (2 * V x * g x ^ 2)) := by
  have h₁ : HasCompactSupport (fun x => 2 * V x * g x ^ 2) :=
    gauss_hcompact_mul_left (gauss_hcompact_sq hc)
  exact ((hM.pow 2).mul ((continuous_const.mul hV).mul (hg.pow 2))).integrable_of_hasCompactSupport
    (gauss_hcompact_mul_left h₁)

private theorem gauss_integrable_laplacian {M g : E → ℝ} (hM : ContDiff ℝ 2 M)
    (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun x => (M x * (g x * g x)) * Δ M x) := by
  have h₁ : HasCompactSupport (fun x => g x * g x) := gauss_hcompact_mul_left hc
  have h₂ : HasCompactSupport (fun x => M x * (g x * g x)) := gauss_hcompact_mul_left h₁
  exact ((hM.continuous.mul (hg.mul hg)).mul (gauss_laplacian_cont hM)).integrable_of_hasCompactSupport
    (h₂.mul_right (f' := Δ M))

/-- The exact equality in Step 3 for compactly supported smooth tests. -/
public theorem gauss_form_conjugation {M A V f g : E → ℝ}
    (hM : ContDiff ℝ 2 M) (hV : Continuous V) (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (hfg : ∀ x, gaussWave E x * f x = M x * g x)
    (hA : ∀ x, Δ M x + 2 * V x * M x = A x * M x) :
    (∫ x, (‖gradient f x‖ ^ 2 - 2 * V x * f x ^ 2) ∂stdGaussian E) =
      gaussOscillatorForm M A g g := by
  let φ := gaussWave E
  let P (x : E) := ‖x‖ ^ 2 / 4 - (Module.finrank ℝ E : ℝ) / 2
  have hφ : ContDiff ℝ 2 φ := (contDiff_infty.mp gauss_wave_smooth) 2
  have hG := gauss_ground_state_dirichlet hM hg hgc
  have hF := gauss_ground_state_dirichlet hφ hf hfc
  have hEq : (fun x => φ x * f x) = fun x => M x * g x := funext hfg
  rw [hEq] at hF
  have hi₀ := gauss_integrable_kinetic hφ.continuous hf hfc
  have hi₁ := gauss_integrable_interaction hφ.continuous hV hf.continuous hfc
  have hi₂ := gauss_integrable_kinetic hM.continuous hg hgc
  have hi₃ := gauss_integrable_laplacian hM hg.continuous hgc
  have hi₄ := gauss_integrable_laplacian hφ hf.continuous hfc
  rw [gauss_wave_integral]
  change (∫ x, φ x ^ 2 * (‖gradient f x‖ ^ 2 - 2 * V x * f x ^ 2)) = _
  simp_rw [mul_sub]
  rw [integral_sub hi₀ hi₁]
  unfold gaussOscillatorForm
  simp_rw [real_inner_self_eq_norm_sq, mul_add]
  have he (x : E) : M x ^ 2 * ((P x - A x) * g x * g x) =
      (φ x * (f x * f x)) * Δ φ x - (M x * (g x * g x)) * Δ M x -
        φ x ^ 2 * (2 * V x * f x ^ 2) := by
    have H := hfg x
    have hφD : Δ φ x = P x * φ x := gauss_wave_laplacian x
    rw [hφD]
    linear_combination (-P x + 2 * V x) * congrArg (fun r : ℝ => r ^ 2) H +
      (M x * g x ^ 2) * (hA x)
  change _ = ∫ x, M x ^ 2 * ‖gradient g x‖ ^ 2 + M x ^ 2 * ((P x - A x) * g x * g x)
  simp_rw [he]
  have hi : Integrable (fun x => (φ x * (f x * f x)) * Δ φ x -
      (M x * (g x * g x)) * Δ M x - φ x ^ 2 * (2 * V x * f x ^ 2)) :=
    (hi₄.sub hi₃).sub hi₁
  have hI : Integrable (fun x => (φ x * (f x * f x)) * Δ φ x -
      (M x * (g x * g x)) * Δ M x) := hi₄.sub hi₃
  rw [integral_add hi₂ hi, integral_sub hI hi₁, integral_sub hi₄ hi₃]
  linarith only [hF, hG]

end KPZ
