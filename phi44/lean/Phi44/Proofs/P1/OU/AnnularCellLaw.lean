module

public import Phi44.Proofs.P1.OU.ObservationCharacteristic
public import Phi44.Proofs.P1.OU.LinearSpectralLaw
public import Phi44.Proofs.P1.OU.SampledTorus

/-!
# The annular limit for the actual cell observations

The sampled critical characteristic limit, the mesh error, and the
linear continuum law give convergence of the cell-averaged tests.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology Finset
open scoped NNReal

namespace Phi44.Proofs

/-- Assemble the three comparisons for a finite annular observation list. -/
public theorem ou_annular_cell_law
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') (φ : ℝ → Ω → Field)
    {ξ' : (ℝ × Space → ℝ) → Ω' → ℝ} {Φ : ℝ → Ω' → RealDistribution} {η ν : ℝ}
    (hΦ : IsLinearSolution η ν ξ' Φ P') (hCov : FreeFieldCovarianceIntegrable.Stmt)
    {a : ℝ} (ha : 0 < a) (K : ℕ) (t : ℕ → ℝ≥0) (f : ℕ → SchwartzTestFn)
    (hs : ∀ j ∈ range K, ∀ q, ouAngularFourier (f j) q ≠ 0 → euclidNorm q ∈ Icc a a⁻¹) :
    let S := fun R : ℝ => ∫ w, Complex.exp (((∑ k ∈ range K, ∑' x : Site,
        ouSampleWeight (f k) R x * φ (R ^ 2 * t (k + 1)) w x : ℝ) : ℂ) * Complex.I) ∂P
    Tendsto S atTop (𝓝 (Real.exp (-ouSpectralHeatVariance (range K) η ν (fun j => t (j + 1)) f / 2) : ℂ)) →
    Tendsto (fun R : ℝ => ouCriticalObservationChar φ P K t f R - S R) atTop (𝓝 0) →
    Tendsto (ouCriticalObservationChar φ P K t f) atTop (𝓝 (ouLinearObservationChar Φ P' K t f)) := by
  intro S hS hE
  have he := ou_linear_annular_characteristic hΦ hCov (range K) (fun j => (t (j + 1) : ℝ)) f
    (fun j _ => NNReal.coe_nonneg (t (j + 1))) ha hs
  rw [ouLinearObservationChar, he]
  simpa only [sub_add_cancel, zero_add] using hE.add hS

end Phi44.Proofs
