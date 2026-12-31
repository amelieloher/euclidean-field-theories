module

public import Phi44.Proofs.P1.OU.LinearSpectralLaw
public import Phi44.Proofs.P1.OU.TestGreenKernel
import Phi44.Proofs.P1.OU.CriticalMarginalMoments
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Stationary variance estimates for compact-frequency linear tests

The whole-axis spectral energy is unchanged when all observation times
are translated. At one time the law is the initial Gaussian marginal.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Phi44.Proofs

/-- Translating all times leaves the whole-axis spectral variance
unchanged. -/
public theorem ou_spectral_heat_variance_translate {ι : Type*} (J : Finset ι)
    (η ν : ℝ) (t : ι → ℝ) (f : ι → SchwartzTestFn) (s : ℝ) :
    ouSpectralHeatVariance J η ν (fun j => t j + s) f = ouSpectralHeatVariance J η ν t f := by
  let V := fun r => ∫ p,
    ‖ouSpectralHeat J (η * ν) (fun j => t j + s) (fun j => ouRealSchwartzFourier (f j)) r p‖ ^ 2
  change 2 * η * (∫ r, V r) = _
  rw [← integral_add_right_eq_self (f := V) s]
  unfold ouSpectralHeatVariance
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun r => ?_
  apply integral_congr_ae
  exact Eventually.of_forall fun p => congrArg (fun z : ℂ => ‖z‖ ^ 2)
    (ou_spectral_heat_time_translate J (η * ν) t (fun j => ouRealSchwartzFourier (f j)) r s p)

/-- A single test of compact Fourier support has the same one-time
law as the corresponding initial test. -/
public theorem ou_linear_compact_marginal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : (ℝ × Space → ℝ) → Ω → ℝ} {D : ℝ → Ω → RealDistribution} {η ν : ℝ}
    (h : IsLinearSolution η ν ξ D P) (hCov : FreeFieldCovarianceIntegrable.Stmt)
    {t : ℝ} (ht : 0 ≤ t) (f : SchwartzTestFn) {B : ℝ}
    (hs : ∀ q, ouAngularFourier f q ≠ 0 → euclidNorm q ≤ B) :
    HasLaw (fun w => D t w f) (P.map (fun w => D 0 w f)) P := by
  let J : Finset Unit := {()}
  let F : Unit → SchwartzTestFn := fun _ => f
  have htLaw := ou_linear_compact_gaussian_sum h hCov J (fun _ => t) F
    (fun _ _ => ht) (fun _ _ => hs)
  have h0Law := ou_linear_compact_gaussian_sum h hCov J (fun _ => 0) F
    (fun _ _ => le_rfl) (fun _ _ => hs)
  have he := ou_spectral_heat_variance_translate J η ν (fun _ => 0) F t
  simp only [zero_add] at he
  rw [he] at htLaw
  simp only [J, F, Finset.sum_singleton] at htLaw h0Law
  rw [h0Law.map_eq]
  exact htLaw

/-- The covariance of a bounded Schwartz test admits the same
adjustable-radius bound as the lattice Green energy. -/
public theorem ou_free_field_covariance_bound (hCov : FreeFieldCovarianceIntegrable.Stmt)
    {ν : ℝ} (hν : 0 < ν) (f : SchwartzTestFn) {A d : ℝ} (hd : 0 < d)
    (hA : ∀ᵐ y ∂volume, |f y| ≤ A) :
    freeFieldCovariance ν f f ≤ ν⁻¹ * (4 * Real.pi ^ 2)⁻¹ *
      ((A * (d ^ 2 * ouTestGreenUnit) + (d ^ 2)⁻¹ * ∫ v, |f v|) * ∫ u, |f u|) := by
  let B := A * (d ^ 2 * ouTestGreenUnit) + (d ^ 2)⁻¹ * ∫ v, |f v|
  have hB (x : Space) := ou_test_green_kernel_le f.integrable hd hA x
  have hI := (hCov f f).2
  have hF := f.integrable (μ := volume) |>.abs.const_mul ((4 * Real.pi ^ 2)⁻¹ * B)
  unfold freeFieldCovariance
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((integral_mono hI hF fun x => ?_).trans_eq ?_) (inv_nonneg.mpr hν.le)
  · have hh (y : Space) :
        ‖f x * f y / (4 * Real.pi ^ 2 * ‖x - y‖ ^ 2)‖ =
          ((4 * Real.pi ^ 2)⁻¹ * |f x|) * (|f y| / ‖y - x‖ ^ 2) := by
      rw [Real.norm_eq_abs, norm_sub_rev, abs_div, abs_mul,
        abs_of_nonneg (show 0 ≤ 4 * Real.pi ^ 2 * ‖y - x‖ ^ 2 by positivity)]
      ring
    have hh' := norm_integral_le_integral_norm (μ := volume) (fun y => f x * f y / (4 * Real.pi ^ 2 * ‖x - y‖ ^ 2))
    simp_rw [hh] at hh'
    rw [integral_const_mul] at hh'
    exact ((le_abs_self _).trans hh').trans ((mul_le_mul_of_nonneg_left (hB x).2 (by positivity)).trans_eq (by ring))
  · rw [integral_const_mul]
    ring

/-- The mean absolute value of a compact-frequency real observation is
bounded by the square root of the initial covariance bound. -/
public theorem ou_linear_compact_mean_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (ℝ × Space → ℝ) → Ω → ℝ} {D : ℝ → Ω → RealDistribution} {η ν : ℝ}
    (h : IsLinearSolution η ν ξ D P) (hCov : FreeFieldCovarianceIntegrable.Stmt)
    {t : ℝ} (ht : 0 ≤ t) (f : SchwartzTestFn) {B : ℝ}
    (hs : ∀ q, ouAngularFourier f q ≠ 0 → euclidNorm q ≤ B) :
    Integrable (fun w => D t w f) P ∧
      (∫ w, |D t w f| ∂P) ≤ Real.sqrt (freeFieldCovariance ν f f) := by
  have hLaw := ou_linear_compact_marginal h hCov ht f hs
  have hInit := h.initial_gaussian.hasGaussianLaw_eval f
  have hInt : Integrable (fun w => (D 0 w f) ^ 2) P := hInit.memLp_two.integrable_sq
  have he : (∫ w, (D 0 w f) ^ 2 ∂P) = freeFieldCovariance ν f f := by
    simpa only [pow_two] using h.initial_covariance f f
  have hEq : (∫⁻ w, ‖D t w f‖ₑ ^ 2 ∂P) = ENNReal.ofReal (freeFieldCovariance ν f f) := by
    rw [← lintegral_map' (measurable_enorm.pow_const 2).aemeasurable hLaw.aemeasurable, hLaw.map_eq,
      lintegral_map' (measurable_enorm.pow_const 2).aemeasurable hInit.aemeasurable]
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => sq_nonneg _), he]
  obtain ⟨hi, hle⟩ := ou_first_moment_of_second hLaw.aemeasurable.aestronglyMeasurable
    ENNReal.ofReal_lt_top hEq.le
  refine ⟨hi, hle.trans_eq ?_⟩
  have hnn := (integral_nonneg (fun w => sq_nonneg (D 0 w f))).trans_eq he
  rw [ENNReal.ofReal_rpow_of_nonneg hnn (by positivity), ENNReal.toReal_ofReal (by positivity),
    show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

end Phi44.Proofs
