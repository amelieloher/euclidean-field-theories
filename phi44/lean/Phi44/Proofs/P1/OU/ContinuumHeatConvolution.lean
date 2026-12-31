module

public import Phi44.Proofs.P1.OU.ContinuumFourierHeat
public import Phi44.Proofs.P1.OU.BackwardHeatSchwartz
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import Phi44.Proofs.S1011.Cov.MomentumGeometry

/-!
# The annular heat orbit as a convolution

Use the inverse Fourier Gaussian and Fubini to identify the physical
convolution, including the normalization of the heat kernel.
-/

open Filter MeasureTheory
open scoped FourierTransform

namespace Phi44.Proofs

private noncomputable def ouHeatMultiplier4 (s : ℝ) (p : Space) : ℝ :=
  Real.exp (-s * ((2 * Real.pi) ^ 2 * ‖p‖ ^ 2))

private theorem ou_heat_multiplier_integrable {s : ℝ} (hs : 0 < s) :
    Integrable (ouHeatMultiplier4 s) := by
  let b := s * (2 * Real.pi) ^ 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hi := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Space) (b := (b : ℂ))
    (by simpa only [Complex.ofReal_re] using hb) 0 (0 : Space)
  have he (p : Space) :
      ‖Complex.exp (-(b : ℂ) * (‖p‖ : ℂ) ^ 2 + 0 * (↑(inner ℝ (0 : Space) p) : ℂ))‖ =
        ouHeatMultiplier4 s p := by
    rw [zero_mul, add_zero, Complex.norm_exp]
    congr 1
    simp [b, Complex.mul_re, pow_two]
    ring
  simpa only [he] using hi.norm

private noncomputable def ouHeatFourierPhase (p x : Space) : ℂ :=
  Complex.exp ((↑(2 * Real.pi * inner ℝ p x) : ℂ) * Complex.I)

private theorem ou_heat_fourier_phase_sub (p x y : Space) :
    ouHeatFourierPhase p (x - y) =
      ouHeatFourierPhase p x * Complex.exp ((↑(-2 * Real.pi * inner ℝ y p) : ℂ) * Complex.I) := by
  rw [ouHeatFourierPhase, ouHeatFourierPhase, ← Complex.exp_add, inner_sub_right, real_inner_comm p y]
  congr 1
  push_cast
  ring

private theorem ou_heat_fourier_phase_norm (p x : Space) :
    ‖ouHeatFourierPhase p x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- At positive heat time a Schwartz orbit with the stated spectrum
is the convolution of the initial test with the physical heat kernel.
The kernel-product integrability is included. -/
public theorem ou_heat_schwartz_convolution (h v : SchwartzTestFn) {s : ℝ} (hs : 0 < s)
    (hv : ∀ q, ouAngularFourier v q =
      (Real.exp (-s * euclidNorm q ^ 2) : ℂ) * ouAngularFourier h q) (x : Space) :
    Integrable (fun y => ouHeatKernel4 s (x - y) * h y) ∧
      v x = ∫ y, ouHeatKernel4 s (x - y) * h y := by
  let H : SchwartzMap Space ℂ := 𝓕 (h.postcompCLM Complex.ofRealCLM)
  let V : SchwartzMap Space ℂ := 𝓕 (v.postcompCLM Complex.ofRealCLM)
  let M := ouHeatMultiplier4 s
  have hV (p : Space) : V p = (M p : ℂ) * H p := by
    let q : Fin 4 → ℝ := (2 * Real.pi) • WithLp.ofLp p
    have hq : (2 * Real.pi)⁻¹ • (WithLp.toLp 2 q : Space) = p := by
      change (2 * Real.pi)⁻¹ • ((2 * Real.pi) • p) = p
      rw [smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
    have hn' : ‖(WithLp.toLp 2 (WithLp.ofLp p) : Space)‖ = euclidNorm (WithLp.ofLp p) := by
      rw [EuclideanSpace.norm_eq]
      simp only [euclidNorm, Real.norm_eq_abs, sq_abs]
    have hn : euclidNorm q = (2 * Real.pi) * ‖p‖ := by
      rw [covariance_euclidNorm_smul, abs_of_pos Real.two_pi_pos, ← hn', WithLp.toLp_ofLp]
    simpa only [ouAngularFourier, hq, hn, mul_pow, V, H, M, ouHeatMultiplier4] using hv q
  let F : Space × Space → ℂ := fun z =>
    ouHeatFourierPhase z.2 (x - z.1) * (M z.2 : ℂ) * (h z.1 : ℂ)
  have hi : Integrable F ((volume : Measure Space).prod volume) := by
    have hJ := (h.integrable (μ := volume)).abs.mul_prod (ou_heat_multiplier_integrable hs)
    have hC : Continuous F := by
      unfold F M ouHeatFourierPhase ouHeatMultiplier4
      fun_prop
    refine hJ.mono' hC.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    simp only [F, norm_mul, ou_heat_fourier_phase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
    dsimp only [M, ouHeatMultiplier4]
    rw [abs_of_nonneg (Real.exp_pos _).le, mul_comm]
  have hPhysical (y : Space) : (∫ p, F (y, p)) =
      (ouHeatKernel4 s (x - y) * h y : ℝ) := by
    dsimp only [F]
    rw [integral_mul_const, Complex.ofReal_mul]
    congr 1
    have h' := ou_heat_kernel_inverse_fourier hs (x - y)
    rw [Real.fourierInv_eq'] at h'
    exact h'
  have hSpectral (p : Space) : (∫ y, F (y, p)) = ouHeatFourierPhase p x * V p := by
    simp only [F, ou_heat_fourier_phase_sub]
    rw [hV]
    have hH : H p = ∫ y, Complex.exp ((↑(-2 * Real.pi * inner ℝ y p) : ℂ) * Complex.I) *
        (h y : ℂ) := by
      change (𝓕 (h.postcompCLM Complex.ofRealCLM)) p = _
      rw [SchwartzMap.fourier_coe, Real.fourier_eq']
      rfl
    rw [hH, ← mul_assoc, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by ring
  have hSwap := integral_integral_swap (μ := volume) (ν := volume)
    (f := fun y p => F (y, p)) hi
  simp_rw [hPhysical, hSpectral] at hSwap
  have hInv := congrArg (fun z : SchwartzMap Space ℂ => z x)
    (FourierTransform.fourierInv_fourier_eq (F := SchwartzMap Space ℂ) (v.postcompCLM Complex.ofRealCLM))
  change (𝓕⁻ V) x = (v x : ℂ) at hInv
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hInv
  have hE : (∫ y, ((ouHeatKernel4 s (x - y) * h y : ℝ) : ℂ)) = (v x : ℂ) := by
    exact hSwap.trans hInv
  have hReal : Integrable (fun y => ouHeatKernel4 s (x - y) * h y) := by
    have hh := Complex.reCLM.integrable_comp hi.integral_prod_left
    simpa only [Function.comp_def, hPhysical, Complex.reCLM_apply, Complex.ofReal_re] using hh
  refine ⟨hReal, ?_⟩
  have hh := Complex.ofRealCLM.integral_comp_comm hReal
  simp only [Complex.ofRealCLM_apply] at hh
  exact Complex.ofReal_injective (hE.symm.trans hh)

end Phi44.Proofs
