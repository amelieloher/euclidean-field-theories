module

public import KPZ.Defs.MatrixMeasurements
public import KPZ.Defs.StationaryLinear
public import Mathlib.Probability.Moments.Covariance

/-! Linear directional covariance and uniform estimates for its derivatives. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- Lemma 7.3, analytic part.
The covariance C_{d,l} and its first three derivatives are uniformly bounded on [0,2],
converge to the planar cutoff-free values at rate O(d² + l⁻¹), and C(0) and -C'(s)
are uniformly positive. Derivatives at zero use the right half-line.
Strict decrease on all of [0,∞) records the positive Fourier weights used in Proposition 7.5. -/
def DirectionalLinearCovariance.partBounds.Stmt : Prop :=
  ∀ (η : Mollifier) (ψ : MatrixBump), ∃ C : ℝ, 0 < C ∧
    ∀ d ∈ Set.Ioc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
      let f := directionalCovariance η ψ d l
      let g := directionalCovariance η ψ 0 ⊤
      StrictAntiOn f (Set.Ici 0) ∧
      ContDiffOn ℝ 3 f (Set.Ici 0) ∧ ContDiffOn ℝ 3 g (Set.Ici 0) ∧
      C⁻¹ ≤ f 0 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 2, C⁻¹ ≤ -derivWithin f (Set.Ici 0) s) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 2, ∀ j ≤ 3,
        |iteratedDerivWithin j f (Set.Ici 0) s| ≤ C ∧
        |iteratedDerivWithin j f (Set.Ici 0) s - iteratedDerivWithin j g (Set.Ici 0) s| ≤
          C * (d ^ 2 + l.toReal⁻¹)

/-- Lemma 7.3, linear field part.
The first variation of Φ₁ has the stationary linear covariance (v/N) C_{d,l}(N|t-r|).
The variance and energy follow by evaluating at equal times and integrating the
covariance difference. The integral against β_τ is integrable. These identities
identify the linear entries in Definition 3.1. -/
def DirectionalLinearCovariance.partField.Stmt : Prop :=
  ∀ (η : Mollifier) (ψ : MatrixBump)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    1 ≤ l → l < ⊤ → ∀ d ∈ Set.Ioc (0 : ℝ) 1, ∀ v N : ℝ, 0 < v → 0 < N →
    let F := fun t ω => Real.sqrt v * ∫ x in cell l,
      periodize l (directionalTestNumerator η ψ d 0) x * stationaryHeatHeight η d N ξ t ω x
    (∀ t, MemLp (F t) 2 P) ∧
    (∀ t r, covariance (F t) (F r) P =
      (v / N) * directionalCovariance η ψ d l (N * |t-r|)) ∧
    (∀ t, variance (F t) P = (v / N) * directionalCovariance η ψ d l 0) ∧
    ∀ τ ∈ Set.Ioc (0 : ℝ) 1,
      let energy := fun t => ∫ ω, F 0 ω * (F 0 ω - F t ω) ∂P
      Integrable energy (scaledObservationTimeLaw τ) ∧
      2 * (∫ t, energy t ∂scaledObservationTimeLaw τ) = v * linearDirectionalEnergy η ψ d τ l N

end KPZ
