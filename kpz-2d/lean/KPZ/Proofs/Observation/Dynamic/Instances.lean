module

public import KPZ.Defs.Observation.Dynamic

/-!
# The dynamic measurements of the original paper are the instance ν = β_τ

Each object of `KPZ.Defs.Observation.Dynamic` at the law β_τ = `KPZ.scaledObservationTimeLaw τ`
is the object of `KPZ.Defs.MatrixMeasurements` (Definition 3.1 of the original paper), by `rfl`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Observation

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω] (η : Mollifier) (ψ : MatrixBump)
  (d v τ : ℝ) (μ : Measure Height) (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ)

theorem energyPairing_scaled (V V' : Height → ℝ) :
    energyPairing (scaledObservationTimeLaw τ) η d v μ P ξ V V' =
      KPZ.energyPairing η d v τ μ P ξ V V' := rfl

theorem directionalSkew_scaled :
    directionalSkew (scaledObservationTimeLaw τ) η ψ d v μ P ξ =
      KPZ.directionalSkew η ψ d v τ μ P ξ := rfl

theorem linearDirectionalEnergy_scaled (N : ℝ) :
    linearDirectionalEnergy (scaledObservationTimeLaw τ) η ψ d l N =
      KPZ.linearDirectionalEnergy η ψ d τ l N := rfl

theorem directionalNoise_scaled :
    directionalNoise (scaledObservationTimeLaw τ) η ψ d v μ P ξ =
      KPZ.directionalNoise η ψ d v τ μ P ξ := rfl

theorem isSkewNormalization_scaled (s : ℝ) :
    IsSkewNormalization (scaledObservationTimeLaw τ) η ψ d P ξ s ↔
      KPZ.IsSkewNormalization η ψ d τ P ξ s := Iff.rfl

theorem directionalNonlinearity_scaled (s : ℝ) :
    directionalNonlinearity (scaledObservationTimeLaw τ) η ψ d v μ P ξ s =
      KPZ.directionalNonlinearity η ψ d v τ μ P ξ s := rfl

theorem isDirectionalRate_scaled (N : ℝ) :
    IsDirectionalRate (scaledObservationTimeLaw τ) η ψ d v μ P ξ N ↔
      KPZ.IsDirectionalRate η ψ d v τ μ P ξ N := Iff.rfl

theorem directionalCoupling_scaled (s N : ℝ) :
    directionalCoupling (scaledObservationTimeLaw τ) η ψ d v μ P ξ s N =
      KPZ.directionalCoupling η ψ d v τ μ P ξ s N := rfl

end KPZ.Observation
