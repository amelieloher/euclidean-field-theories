module

public import KPZ.Defs.Observations

/-! The case of Theorem 6.4 without short initial positions, from which Step 6 of the proof of
Theorem 6.4 deduces the theorem. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

/-- Theorem 6.4 for observations without positions from `m₁(H₀)` (`n₀' = 0`): the case proved by
Steps 1 to 5 (the proof of Theorem 6.4). The text is that of `ObservationExpansion.Stmt` with the
extra hypothesis `a.initialShort = 0`. -/
def LongInitialExpansion : Prop :=
  ∀ (η : Mollifier) (k n : ℕ), ∃ u₀ θ C : ℝ, 0 < u₀ ∧ 0 < θ ∧ 0 < C ∧
    ∀ a : ObservationShape, a.initialShort = 0 → a.size ≤ n →
    ∃ (A : ℝ → ℝ≥0∞ → ℝ → ℕ → SignedMeasure (Fin a.positions → Plane))
      (B : ℝ → ℕ → SignedMeasure (Fin a.positions → Plane)),
    (∀ j ≤ k, ∀ S : Set (Fin a.positions → Plane), MeasurableSet S →
      Measurable (fun T => B T j S) ∧
        ∀ d : ℝ, ∀ l : ℝ≥0∞, Measurable (fun T => A d l T j S)) ∧
    (∀ T ∈ Set.Icc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l →
      ∀ d : ℝ, 0 < d → d ≤ 1 →
      let μ := if l = ⊤ then B T else A d l T
      (∀ j ≤ k,
        (∫⁻ X, ENNReal.ofReal (Real.exp ((⨆ i : Fin a.positions, torusNorm l (X i)) ^ 2 / C))
          ∂(μ j).totalVariation) ≤ ENNReal.ofReal C) ∧
      (∀ f : (Fin a.positions → Plane) → ℝ, Measurable f → IsPeriodicTest l f →
        (∀ X, |f X| ≤ 1) → integrateSigned (μ 0) f = observationFreeIntegral l T a f) ∧
      (∀ j ≤ k, ∀ f : Fin a.positions → Plane → ℝ,
        (∀ i, Measurable (f i) ∧ IsPeriodic l (f i) ∧ ∀ x, |f i x| ≤ 1) →
        ∀ J : Finset (Fin a.positions),
        (∀ i ∈ J, ∫ x, f i x ∂observationFreeLaw T (a.group i) = 0) →
        (2 * j < J.card + a.firstPower + a.secondPower ∨
          j < (if 0 < a.firstPower then 1 else 0) + (if 0 < a.secondPower then 1 else 0)) →
        integrateSigned (μ j) (fun X => ∏ i, f i (X i)) = 0)) ∧
    (∀ T ∈ Set.Icc (0 : ℝ) 1, ∀ d : ℝ, 0 < d → d ≤ 1 →
      ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
      (∀ j ≤ k, IsProjectedMeasure l (A d l T j)) ∧
      ExpansionCoefficients (weightedVariation 1) k C θ d l.toReal
        (A d l T) (fun j => (B T j).map (projectPositions l))) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      1 ≤ l → l < ⊤ → ∀ d v : ℝ, WeakCoupling η u₀ d v →
      ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
      ∀ T ∈ Set.Icc (0 : ℝ) 1, ∃ ν : SignedMeasure (Fin a.positions → Plane),
        IsObservation η d v μ P ξ T a ν ∧
        ExpansionError (weightedVariation 1) k C (referenceCoupling η d v) ν (A d l T)

end KPZ
