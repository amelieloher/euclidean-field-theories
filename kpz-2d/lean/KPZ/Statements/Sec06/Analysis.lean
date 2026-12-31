module

public import KPZ.Defs.WeakExpansion
public import Mathlib.Algebra.MvPolynomial.Degrees

/-! The deterministic estimates used by the expansions in Section 6. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

/-- Uniqueness of the coefficients in Definition 6.2 (Section 6.2).
For real-valued expansions, any two polynomials with an error O(u^(k+1)) at
arbitrarily small positive u have the same coefficients through degree k.
For signed measures this applies after integration against each bounded test.
Here all u in a small interval are available, as in the paper at fixed d. -/
def ScalarExpansionCoefficientsUnique.Stmt : Prop :=
  ∀ (k : ℕ) (u₀ C : ℝ), 0 < u₀ →
    ∀ (X : ℝ → ℝ) (A B : ℕ → ℝ),
      (∀ u ∈ Set.Ioc (0 : ℝ) u₀,
        |X u - expansionPolynomial k u A| ≤ C * u ^ (k+1) ∧
        |X u - expansionPolynomial k u B| ≤ C * u ^ (k+1)) →
      ∀ j ≤ k, A j = B j

/-- The comparison after Definition 6.2 (Section 6.2).
For f = g/p_s bounded by U, the periodised ratio is bounded by U everywhere and
differs from f on the central quarter by at most CU exp(-c l²).
We write g = p_s f, so this also applies to the small numerator smoothing times
in the proof of Lemma 6.10. -/
def PeriodisedHeatRatio.partComparison.Stmt : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → ∀ s ∈ Set.Icc (1 : ℝ) 2,
    ∀ U : ℝ, 0 ≤ U → ∀ f : Plane → ℝ, Measurable f → (∀ x, |f x| ≤ U) →
      let fₗ := fun x => periodize l (fun y => heatKernel s y * f y) x /
        periodize l (heatKernel s) x
      (∀ x, |fₗ x| ≤ U) ∧
        ∀ x, ‖x‖ ≤ l.toReal / 4 → |fₗ x - f x| ≤ C * U * Real.exp (-c * l.toReal ^ 2)

/-- The deterministic part of the proof of Lemma 6.9.
Normalising a positive density q against a probability reference changes it by the
absolute deviation of its mass from one. The triangle inequality gives the displayed
comparison. This is stated for arbitrary integrable q with positive mass, and is used
with q = exp(H), relative to a heat kernel. -/
def NormalizeDensity.partVariation.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ],
    ∀ q : X → ℝ, Integrable q μ → (∀ᵐ x ∂μ, 0 ≤ q x) → 0 < (∫ x, q x ∂μ) →
      (∫ x, |q x / (∫ y, q y ∂μ) - 1| ∂μ) ≤ 2 * ∫ x, |q x - 1| ∂μ

/-- The deterministic part of Lemma 6.8.
The local approximation bound and coefficient bound imply the global estimate on
[0,U]^m, by using a polynomial bound when the distance from one exceeds 1/2.
The sup norm on the finite tuple is zero on the empty tuple. -/
def SampledFunctionExpansion.partPointwise.Stmt : Prop :=
  ∀ k m : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ U : ℝ, 1 ≤ U → ∀ (Υ : (Fin m → ℝ) → ℝ) (Q : MvPolynomial (Fin m) ℝ),
      Q.totalDegree ≤ 2 * k + 1 → (∀ p, |Q.coeff p| ≤ U) →
      (∀ z, ‖z - 1‖ ≤ 1 / 2 → |Υ z - MvPolynomial.eval z Q| ≤ U * ‖z - 1‖ ^ (2*k+2)) →
      ∀ z, (∀ i, z i ∈ Set.Icc (0 : ℝ) U) →
        |Υ z - MvPolynomial.eval z Q| ≤ C * (U ^ (2*k+2) + |Υ z|) * ‖z - 1‖ ^ (2*k+2)

end KPZ
