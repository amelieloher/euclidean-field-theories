module

public import KPZ.Defs.Noise
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Scalar identities for white noise

The centered Gaussian covariance in the definition of white noise gives almost sure
linearity at fixed tests and the Gaussian exponential identity used in
Sections 8.2 and 8.3.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProductSpace

namespace KPZ.IsWhiteNoise

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
include hξ

private theorem test_memLp (h : NoiseSpace l) : MemLp (ξ h) 2 P :=
  (hξ.isGaussianProcess.hasGaussianLaw_eval h).memLp_two

/-- White noise evaluated at a fixed test has the centered Gaussian law with variance
given by the squared Hilbert norm of that test. -/
theorem hasLaw_eval (h : NoiseSpace l) :
    HasLaw (ξ h) (gaussianReal 0 (‖h‖ ^ 2).toNNReal) P := by
  let := hξ.isGaussianProcess.isProbabilityMeasure
  let hg := hξ.isGaussianProcess.hasGaussianLaw_eval h
  refine ⟨hg.aemeasurable, ?_⟩
  rw [hg.map_eq_gaussianReal, hξ.integral_eq_zero]
  congr 1
  rw [variance_eq_sub (hξ.test_memLp h), hξ.integral_eq_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    sub_zero]
  simp only [Pi.pow_apply, pow_two]
  rw [hξ.integral_mul, real_inner_self_eq_norm_sq, pow_two]

private noncomputable def evalLp (hξ : IsWhiteNoise l ξ P) (h : NoiseSpace l) : Lp ℝ 2 P :=
  (hξ.test_memLp h).toLp (ξ h)

private theorem coe_evalLp (h : NoiseSpace l) : ⇑(hξ.evalLp h) =ᵐ[P] ξ h :=
  (hξ.test_memLp h).coeFn_toLp

private theorem inner_evalLp (h k : NoiseSpace l) :
    ⟪hξ.evalLp h, hξ.evalLp k⟫_ℝ = ⟪h, k⟫_ℝ := by
  rw [L2.inner_def, ← hξ.integral_mul]
  apply integral_congr_ae
  filter_upwards [hξ.coe_evalLp h, hξ.coe_evalLp k] with ω hh hk
  rw [hh, hk, real_inner_comm]
  rfl

/-- For fixed tests, scalar multiplication and addition commute almost surely with evaluation
of the white noise. -/
theorem ae_eval_smul_add (a : ℝ) (h k : NoiseSpace l) :
    ξ (a • h + k) =ᵐ[P] fun ω => a * ξ h ω + ξ k ω := by
  have heq : hξ.evalLp (a • h + k) = a • hξ.evalLp h + hξ.evalLp k := by
    rw [← sub_eq_zero, ← @inner_self_eq_zero ℝ]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hξ.inner_evalLp]
    ring
  filter_upwards [hξ.coe_evalLp (a • h + k), hξ.coe_evalLp h, hξ.coe_evalLp k,
    Lp.coeFn_smul a (hξ.evalLp h), Lp.coeFn_add (a • hξ.evalLp h) (hξ.evalLp k)]
    with ω hsum hh hk hs ha
  have hω := congrArg (fun f : Lp ℝ 2 P => f ω) heq
  rw [hsum, ha] at hω
  simpa only [Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hh, hk] using hω

/-- White-noise evaluation is additive almost surely. -/
theorem ae_eval_sub (h k : NoiseSpace l) :
    (fun ω => ξ h ω - ξ k ω) =ᵐ[P] ξ (h - k) := by
  have hs := hξ.ae_eval_smul_add 1 (h - k) k
  rw [one_smul, sub_add_cancel] at hs
  filter_upwards [hs] with ω hω
  rw [hω, one_mul, add_sub_cancel_right]

/-- The exponential of the evaluation at a fixed test is integrable. -/
theorem integrable_exp_eval (h : NoiseSpace l) :
    Integrable (fun ω => Real.exp (ξ h ω)) P := by
  change Integrable (Real.exp ∘ ξ h) P
  simpa only [one_mul] using
    (hξ.hasLaw_eval h).integrable_comp (integrable_exp_mul_gaussianReal 1)

/-- The Laplace transform at one of the white noise evaluated at a fixed test. -/
theorem integral_exp_eval (h : NoiseSpace l) :
    ∫ ω, Real.exp (ξ h ω) ∂P = Real.exp (‖h‖ ^ 2 / 2) := by
  simpa only [mgf, one_mul, mul_zero, zero_add, one_pow, mul_one, Real.coe_toNNReal _ (sq_nonneg _)]
    using mgf_gaussianReal (hξ.hasLaw_eval h) 1

end KPZ.IsWhiteNoise
