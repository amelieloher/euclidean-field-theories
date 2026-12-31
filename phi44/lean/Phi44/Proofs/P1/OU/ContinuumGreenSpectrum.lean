module

public import Phi44.Proofs.P1.OU.ContinuumGreenPairing
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Function.L2Space
import Phi44.Proofs.S1011.Cov.MomentumGeometry

/-!
# Frequency-space variance of an annular free-field test

Plancherel and the absolutely integrable heat representation identify
the Green pairing of a test with itself, in the ordinary Fourier
convention corresponding to paper line 5005.
-/

open Filter MeasureTheory Set
open scoped FourierTransform

namespace Phi44.Proofs

/-- The nonnegative Fourier symbol of minus the Laplacian in the
ordinary Fourier convention. -/
@[expose] public noncomputable def ouHeatSymbol4 (p : Space) : ℝ :=
  (2 * Real.pi) ^ 2 * ‖p‖ ^ 2

/-- Formula for the usual Fourier transform of a heat orbit. -/
public theorem ou_heat_orbit_spectral (h v : SchwartzTestFn) (s : ℝ)
    (hv : ∀ q, ouAngularFourier v q =
      (Real.exp (-s * euclidNorm q ^ 2) : ℂ) * ouAngularFourier h q) (p : Space) :
    (𝓕 (v.postcompCLM Complex.ofRealCLM)) p =
      (Real.exp (-s * ouHeatSymbol4 p) : ℂ) * (𝓕 (h.postcompCLM Complex.ofRealCLM)) p := by
  let q : Fin 4 → ℝ := (2 * Real.pi) • WithLp.ofLp p
  have hq : (2 * Real.pi)⁻¹ • (WithLp.toLp 2 q : Space) = p := by
    change (2 * Real.pi)⁻¹ • ((2 * Real.pi) • p) = p
    rw [smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
  have hn' : ‖(WithLp.toLp 2 (WithLp.ofLp p) : Space)‖ = euclidNorm (WithLp.ofLp p) := by
    rw [EuclideanSpace.norm_eq]
    simp only [euclidNorm, Real.norm_eq_abs, sq_abs]
  have hn : euclidNorm q = (2 * Real.pi) * ‖p‖ := by
    rw [covariance_euclidNorm_smul, abs_of_pos Real.two_pi_pos, ← hn', WithLp.toLp_ofLp]
  simpa only [ouAngularFourier, hq, hn, mul_pow, ouHeatSymbol4] using hv q

/-- The real pairing of a test with its heat evolution is the
Fourier energy with the heat multiplier. -/
public theorem ou_heat_orbit_pairing_plancherel (h v : SchwartzTestFn) (s : ℝ)
    (hv : ∀ q, ouAngularFourier v q =
      (Real.exp (-s * euclidNorm q ^ 2) : ℂ) * ouAngularFourier h q) :
    (∫ x, h x * v x) = ∫ p, Real.exp (-s * ouHeatSymbol4 p) *
      ‖(𝓕 (h.postcompCLM Complex.ofRealCLM)) p‖ ^ 2 := by
  let F := h.postcompCLM Complex.ofRealCLM
  let V := v.postcompCLM Complex.ofRealCLM
  let B (f g : SchwartzMap Space ℂ) := fun x => inner ℂ (f x) (g x)
  have hi (f g : SchwartzMap Space ℂ) : Integrable (B f g) := by
    have hh := ((f.memLp 2 (μ := volume)).norm).integrable_mul ((g.memLp 2 (μ := volume)).norm)
    refine hh.mono' ((f.continuous.inner g.continuous).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => norm_inner_le_norm (f x) (g x)
  have hp := congrArg Complex.re (SchwartzMap.integral_inner_fourier_fourier F V)
  change RCLike.re (∫ p, B (𝓕 F) (𝓕 V) p) = RCLike.re (∫ p, B F V p) at hp
  rw [← integral_re (hi (𝓕 F) (𝓕 V)), ← integral_re (hi F V)] at hp
  symm
  convert hp using 1
  · apply integral_congr_ae
    refine Eventually.of_forall fun p => ?_
    have he := ou_heat_orbit_spectral h v s hv p
    change (𝓕 V) p = _ at he
    change _ = (inner ℂ ((𝓕 F) p) ((𝓕 V) p)).re
    rw [he]
    change Real.exp (-s * ouHeatSymbol4 p) * ‖(𝓕 F) p‖ ^ 2 =
      (inner ℂ ((𝓕 F) p) ((Real.exp (-s * ouHeatSymbol4 p) : ℂ) • (𝓕 F) p)).re
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact congrArg (fun x : ℝ => Real.exp (-s * ouHeatSymbol4 p) * x)
      (RCLike.re_ofReal_pow (K := ℂ) ‖(𝓕 F) p‖ 2).symm
  · apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    change h x * v x = (inner ℂ (h x : ℂ) (v x : ℂ)).re
    simp [RCLike.inner_apply, Complex.mul_re, mul_comm]

/-- Covariance of a compact-frequency continuum test, as the inverse-symbol
weighted squared Fourier norm. -/
public theorem ou_free_field_covariance_fourier_compact (hCov : FreeFieldCovarianceIntegrable.Stmt)
    (ν : ℝ) (h : SchwartzTestFn) {B : ℝ}
    (hSupport : ∀ q, ouAngularFourier h q ≠ 0 → euclidNorm q ≤ B) :
    freeFieldCovariance ν h h = ν⁻¹ * ∫ p,
      ‖(𝓕 (h.postcompCLM Complex.ofRealCLM)) p‖ ^ 2 / ouHeatSymbol4 p := by
  obtain ⟨v, _, hv⟩ := ou_heat_schwartz_continuous_orbit h B hSupport
  obtain ⟨hi, hEq⟩ := ou_free_field_green_heat_pairing hCov ν h h v hv
  rw [hEq]
  let H : SchwartzMap Space ℂ := 𝓕 (h.postcompCLM Complex.ofRealCLM)
  let K := fun (s : ℝ) (p : Space) => Real.exp (-s * ouHeatSymbol4 p) * ‖H p‖ ^ 2
  have hE (s : ℝ) : (∫ x, h x * v s x) = ∫ p, K s p := ou_heat_orbit_pairing_plancherel h (v s) s (hv s)
  have hK : Measurable (Function.uncurry K) := by
    unfold K ouHeatSymbol4 Function.uncurry
    fun_prop
  let τ := (volume : Measure ℝ).restrict (Ioi 0)
  have hI : Integrable (Function.uncurry K) (τ.prod volume) := by
    apply (integrable_prod_iff hK.aestronglyMeasurable).mpr
    refine ⟨?_, ?_⟩
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs
      have hh := (memLp_two_iff_integrable_sq_norm H.continuous.aestronglyMeasurable).mp (H.memLp 2)
      refine hh.mono' (hK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      refine Eventually.of_forall fun p => ?_
      have hSym : 0 ≤ ouHeatSymbol4 p := by unfold ouHeatSymbol4; positivity
      rw [Real.norm_of_nonneg (by dsimp [K]; positivity)]
      exact mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hs.le hSym]))
    · change Integrable (fun s => ∫ p, ‖K s p‖) τ
      have he (s p : _) : ‖K s p‖ = K s p := Real.norm_of_nonneg (by dsimp [K]; positivity)
      simp_rw [he, ← hE]
      exact hi
  have hTime : ∀ᵐ p : Space ∂volume,
      (∫ s, K s p ∂τ) = ‖H p‖ ^ 2 / ouHeatSymbol4 p := by
    filter_upwards [volume.ae_ne (0 : Space)] with p hp
    have hSym : 0 < ouHeatSymbol4 p := by unfold ouHeatSymbol4; positivity
    have hh := integral_exp_mul_Ioi (a := -ouHeatSymbol4 p) (neg_neg_of_pos hSym) 0
    unfold K
    rw [integral_mul_const]
    rw [show (∫ s, Real.exp (-s * ouHeatSymbol4 p) ∂τ) = (ouHeatSymbol4 p)⁻¹ by
      simpa [τ, mul_comm] using hh]
    ring
  congr 1
  rw [show (fun s => ∫ x, h x * v s x) = _ from funext hE, integral_integral_swap hI]
  exact integral_congr_ae hTime

end Phi44.Proofs
