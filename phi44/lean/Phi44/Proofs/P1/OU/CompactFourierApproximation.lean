module

public import Phi44.Proofs.P1.OU.LowFrequencyApproximation
public import Phi44.Proofs.P1.OU.SchwartzFrequencyCutoff

/-!
# Approximation by real compact-frequency tests

The expanding Fourier cutoff preserves the real Schwartz class and
converges in the Schwartz topology, hence also in spatial L¹ and
the uniform norm.
-/

open Filter MeasureTheory Set Topology Metric
open scoped FourierTransform

namespace Phi44.Proofs

/-- A high-frequency cutoff of a real Schwartz function. -/
@[expose] public noncomputable def ouCompactApprox (r : ℝ) (f : SchwartzTestFn) : SchwartzTestFn :=
  ouRealInverseSpectrum (ouCutoffSpectrum r (ouRealSchwartzFourier f))

/-- The compact-frequency approximations converge in Schwartz space. -/
public theorem ou_compact_approx_tendsto (f : SchwartzTestFn) :
    Tendsto (fun r : ℝ => ouCompactApprox r f) (𝓝[>] 0) (𝓝 f) := by
  have he : ouRealInverseSpectrum (ouRealSchwartzFourier f) = f := by
    change (𝓕⁻ (𝓕 (f.postcompCLM Complex.ofRealCLM))).postcompCLM Complex.reCLM = f
    rw [FourierTransform.fourierInv_fourier_eq]
    ext x
    exact Complex.ofReal_re _
  simpa only [ouCompactApprox, Function.comp_def, he] using
    (ouRealInverseSpectrum.continuous.tendsto (ouRealSchwartzFourier f)).comp
      (ou_cutoff_spectrum_tendsto (ouRealSchwartzFourier f))

/-- Both the shrinking residual and the expanding approximation have
compact Fourier support at any positive cutoff parameter. -/
public theorem ou_compact_approx_support (f : SchwartzTestFn) {r : ℝ} (hr : 0 < r) :
    ∀ q, ouAngularFourier (ouCompactApprox r f) q ≠ 0 → euclidNorm q ≤ 4 * Real.pi / r := by
  intro q hq
  let p : Space := (2 * Real.pi)⁻¹ • WithLp.toLp 2 q
  change ouRealSchwartzFourier (ouCompactApprox r f) p ≠ 0 at hq
  rw [ouCompactApprox, ou_real_inverse_spectrum_fourier _ (ou_cutoff_spectrum_hermitian r f),
    ou_cutoff_spectrum_apply] at hq
  have hb : (r • p) ∈ Function.support (ouFrequencyBump : Space → ℝ) := left_ne_zero_of_smul hq
  rw [ouFrequencyBump.support_eq] at hb
  have hh : ‖r • p‖ < 2 := by
    change dist (r • p) 0 < 2 at hb
    simpa only [dist_zero_right] using hb
  have he : (2 * Real.pi) * ‖p‖ = euclidNorm q := by
    rw [show p = _ from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le),
      ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul, EuclideanSpace.norm_eq]
    simp [euclidNorm, Real.norm_eq_abs, sq_abs]
  rw [norm_smul, Real.norm_of_nonneg hr.le] at hh
  rw [← he]
  apply (le_div_iff₀ hr).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hh.le Real.two_pi_pos.le]

/-- At every small positive cutoff the difference is small in
both spatial L¹ and the supremum norm. -/
public theorem ou_compact_approx_error (f : SchwartzTestFn) :
    ∀ ε > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (∫ y, |f y - ouCompactApprox r f y|) < ε ∧ ∀ y, |f y - ouCompactApprox r f y| < ε := by
  intro ε hε
  let J := SchwartzMap.toLpCLM ℝ ℝ 1 (volume : Measure Space)
  let T := SchwartzMap.toBoundedContinuousFunctionCLM ℝ Space ℝ
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ => f) (𝓝[>] 0) (𝓝 f)).sub
    (ou_compact_approx_tendsto f)
  have he : Tendsto (fun r : ℝ => f - ouCompactApprox r f) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self] using h
  have hJ : Tendsto (fun r : ℝ => ‖J (f - ouCompactApprox r f)‖) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, map_zero, norm_zero] using ((J.continuous.norm).tendsto 0).comp he
  have hT : Tendsto (fun r : ℝ => ‖T (f - ouCompactApprox r f)‖) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, map_zero, norm_zero] using ((T.continuous.norm).tendsto 0).comp he
  filter_upwards [hJ.eventually_lt_const hε, hT.eventually_lt_const hε] with r hj ht
  constructor
  · have hh (g : SchwartzTestFn) : ‖J g‖ = ∫ y, |g y| := by
      rw [SchwartzMap.toLpCLM_apply, SchwartzMap.toLp, Lp.norm_toLp, toReal_eLpNorm,
        lpNorm_one_eq_integral_norm g.continuous.aestronglyMeasurable]
      simp only [Real.norm_eq_abs]
    simpa only [hh, sub_apply] using hj
  · intro y
    exact (BoundedContinuousFunction.norm_coe_le_norm (T (f - ouCompactApprox r f)) y).trans_lt ht

end Phi44.Proofs
