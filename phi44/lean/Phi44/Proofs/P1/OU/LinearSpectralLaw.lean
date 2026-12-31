module

public import Phi44.Proofs.P1.OU.SpectralHeatMildEnergy
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Continuum law from the whole-axis backward heat energy

The initial covariance contributes the energy before time zero and
the driving white noise contributes the energy after zero. This
identifies the limiting variance without extending the solution.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped FourierTransform

namespace Phi44.Proofs

/-- The deterministic stationary variance of the finite heat observation
sum, written in the standard Fourier convention. -/
@[expose] public noncomputable def ouSpectralHeatVariance {ι : Type*} (J : Finset ι)
    (η ν : ℝ) (t : ι → ℝ) (f : ι → SchwartzTestFn) : ℝ :=
  2 * η * ∫ s, ∫ p,
    ‖ouSpectralHeat J (η * ν) t (fun j => ouRealSchwartzFourier (f j)) s p‖ ^ 2

/-- Each real Schwartz observation with angular support away from
zero has standard Fourier support in the matching spectral band. -/
public theorem ou_real_schwartz_symbol_lower (f : SchwartzTestFn) {a B : ℝ} (ha : 0 < a)
    (hs : ∀ q, ouAngularFourier f q ≠ 0 → euclidNorm q ∈ Icc a B) (p : Space)
    (hp : ouRealSchwartzFourier f p ≠ 0) : a ^ 2 ≤ ouHeatSymbol4 p := by
  obtain ⟨he, hq⟩ := ou_real_fourier_frequency f p
  rw [← hq]
  exact pow_le_pow_left₀ ha.le (hs _ (he ▸ hp)).1 2

/-- A finite sum of compact-frequency observations of any linear solution has
the centred Gaussian law with variance from the whole-axis heat profile. -/
public theorem ou_linear_compact_gaussian_sum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : (ℝ × Space → ℝ) → Ω → ℝ} {D : ℝ → Ω → RealDistribution} {η ν : ℝ}
    (h : IsLinearSolution η ν ξ D P) (hCov : FreeFieldCovarianceIntegrable.Stmt)
    {ι : Type*} (J : Finset ι) (t : ι → ℝ) (f : ι → SchwartzTestFn)
    (ht : ∀ j ∈ J, 0 ≤ t j) {B : ℝ}
    (hs : ∀ j ∈ J, ∀ q, ouAngularFourier (f j) q ≠ 0 → euclidNorm q ≤ B) :
    HasLaw (fun w => ∑ j ∈ J, D (t j) w (f j))
      (gaussianReal 0 (ouSpectralHeatVariance J η ν t f).toNNReal) P := by
  have hex (j : ι) : ∃ v : ℝ → SchwartzTestFn, Continuous v ∧
      (j ∈ J → ∀ u q, ouAngularFourier (v u) q =
        (Real.exp (-u * euclidNorm q ^ 2) : ℂ) * ouAngularFourier (f j) q) := by
    classical
    by_cases hj : j ∈ J
    · obtain ⟨v, hvC, hv⟩ := ou_heat_schwartz_continuous_orbit (f j) B fun q hq => hs j hj q hq
      exact ⟨v, hvC, fun _ => hv⟩
    · exact ⟨fun _ => 0, continuous_const, fun h => (hj h).elim⟩
  choose v hvc hv using hex
  let κ := η * ν
  let A := ∑ j ∈ J, v j (κ * t j)
  let W := ∑ j ∈ J, ouMovingNoise 0 (t j) (fun s => v j (κ * (t j - s)))
  let U := ouSpectralHeat J κ t (fun j => ouRealSchwartzFourier (f j))
  have hκ : 0 < κ := mul_pos h.mobility_pos h.stiffness_pos
  have hai (q : Fin 4 → ℝ) (hq : ouAngularFourier A q ≠ 0) : euclidNorm q ≤ B := by
    by_contra hn
    have hz (j : ι) (hj : j ∈ J) : ouAngularFourier (v j (κ * t j)) q = 0 := by
      rw [hv j hj, show ouAngularFourier (f j) q = 0 from by
        by_contra hh
        exact hn (hs j hj q hh), mul_zero]
    apply hq
    let p : Space := (2 * Real.pi)⁻¹ • WithLp.toLp 2 q
    change ouRealSchwartzFourier A p = 0
    rw [show A = _ from rfl, map_sum, sum_apply]
    exact Finset.sum_eq_zero fun j hj => hz j hj
  have h0 := ou_free_field_covariance_fourier_compact hCov ν A hai
  have hPos := ou_spectral_positive_mild_energy J κ t f v (fun j _ => hvc j) hv
  have hNeg := ou_spectral_negative_mild_energy J hκ t f v ht hv
  have hJoint : Integrable (fun z : ℝ × Space => ‖U z.1 z.2‖ ^ 2) (volume.prod volume) :=
    ou_spectral_heat_energy_integrable_all J hκ t _
  have hS : Integrable (fun s => ∫ p, ‖U s p‖ ^ 2) := hJoint.integral_prod_left
  have hsplit : (∫ s in Iio 0, ∫ p, ‖U s p‖ ^ 2) + (∫ s in Ioi 0, ∫ p, ‖U s p‖ ^ 2) =
      ∫ s, ∫ p, ‖U s p‖ ^ 2 := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic]
    exact intervalIntegral.integral_Iic_add_Ioi hS.integrableOn hS.integrableOn
  have hVC : freeFieldCovariance ν A A + 2 * η * (∫ z, W z ^ 2 ∂continuumNoiseIntensity) =
      ouSpectralHeatVariance J η ν t f := by
    unfold ouSpectralHeatVariance
    rw [← hsplit, mul_add, hNeg, ← hPos, h0]
    change ν⁻¹ * (∫ p, ‖ouRealSchwartzFourier A p‖ ^ 2 / ouHeatSymbol4 p) + _ = _
    rw [← mul_assoc, show (2 * η) * (2 * κ)⁻¹ = ν⁻¹ by
      dsimp [κ]
      field_simp [h.mobility_pos.ne', h.stiffness_pos.ne']]
  have hLaw := ou_linear_heat_gaussian_sum h J t f v ht (fun j _ => hvc j) hv
  change HasLaw _ (gaussianReal 0 (freeFieldCovariance ν A A + 2 * η *
    ∫ z, W z ^ 2 ∂continuumNoiseIntensity).toNNReal) P at hLaw
  rw [hVC] at hLaw
  exact hLaw

/-- The annular specialization of the compact-frequency Gaussian law. -/
public theorem ou_linear_annular_gaussian_sum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : (ℝ × Space → ℝ) → Ω → ℝ} {D : ℝ → Ω → RealDistribution} {η ν : ℝ}
    (h : IsLinearSolution η ν ξ D P) (hCov : FreeFieldCovarianceIntegrable.Stmt)
    {ι : Type*} (J : Finset ι) (t : ι → ℝ) (f : ι → SchwartzTestFn)
    (ht : ∀ j ∈ J, 0 ≤ t j) {a B : ℝ} (_ha : 0 < a)
    (hs : ∀ j ∈ J, ∀ q, ouAngularFourier (f j) q ≠ 0 → euclidNorm q ∈ Icc a B) :
    HasLaw (fun w => ∑ j ∈ J, D (t j) w (f j))
      (gaussianReal 0 (ouSpectralHeatVariance J η ν t f).toNNReal) P :=
  ou_linear_compact_gaussian_sum h hCov J t f ht fun j hj q hq => (hs j hj q hq).2

/-- The characteristic integral of the annular continuum observation
sum is the exponential of minus half the deterministic variance. -/
public theorem ou_linear_annular_characteristic
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : (ℝ × Space → ℝ) → Ω → ℝ} {D : ℝ → Ω → RealDistribution} {η ν : ℝ}
    (h : IsLinearSolution η ν ξ D P) (hCov : FreeFieldCovarianceIntegrable.Stmt)
    {ι : Type*} (J : Finset ι) (t : ι → ℝ) (f : ι → SchwartzTestFn)
    (ht : ∀ j ∈ J, 0 ≤ t j) {a B : ℝ} (ha : 0 < a)
    (hs : ∀ j ∈ J, ∀ q, ouAngularFourier (f j) q ≠ 0 → euclidNorm q ∈ Icc a B) :
    (∫ w, Complex.exp (((∑ j ∈ J, D (t j) w (f j) : ℝ) : ℂ) * Complex.I) ∂P) =
      (Real.exp (-ouSpectralHeatVariance J η ν t f / 2) : ℂ) := by
  have hLaw := ou_linear_annular_gaussian_sum h hCov J t f ht ha hs
  have hMeas : Continuous (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul_const _)
  rw [← integral_map hLaw.aemeasurable hMeas.measurable.aestronglyMeasurable, hLaw.map_eq]
  have hV : 0 ≤ ouSpectralHeatVariance J η ν t f :=
    mul_nonneg (by positivity [h.mobility_pos])
      (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
  have he : charFun (gaussianReal 0 (ouSpectralHeatVariance J η ν t f).toNNReal) 1 =
      ∫ y : ℝ, Complex.exp ((y : ℂ) * Complex.I)
        ∂gaussianReal 0 (ouSpectralHeatVariance J η ν t f).toNNReal := by
    rw [charFun_apply_real]
    simp only [Complex.ofReal_one, one_mul]
  rw [← he, charFun_gaussianReal, Real.coe_toNNReal _ hV]
  rw [Complex.ofReal_exp]
  push_cast
  ring_nf

end Phi44.Proofs
