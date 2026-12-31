module

public import KPZ.Defs.Observations
public import Mathlib.Algebra.MvPolynomial.Degrees

/-! Expanding functions of sampled-position statistics. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

/-- Lemma 6.8, Functions of sampled positions.
A local polynomial approximation through degree 2k+1 incurs an O(U^C u^(k+1))
error in its expectation against the sample. The four available maximisers are
selected by a function on Fin m. The fourth-moment input uses an extended integral
and a.e. strong measurability, which together assert the paper's finite fourth moment.
The conclusion includes integrability of the error. Bounds on the component tests
and free centring concern the periodic tests on the lifted free laws. -/
def SampledFunctionExpansion.Stmt : Prop :=
  ∀ (η : Mollifier) (k n : ℕ), ∃ u₀ C : ℝ, 0 < u₀ ∧ 0 < C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    1 ≤ l → l < ⊤ → ∀ d v : ℝ, WeakCoupling η u₀ d v →
    ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
    ∀ T ∈ Set.Icc (0 : ℝ) 1, ∀ U : ℝ, 1 ≤ U → ∀ a : ObservationShape, a.size ≤ n →
    ∀ m : ℕ, m ≤ n → ∀ index : Fin m → Fin 4,
    ∀ φ : Fin a.positions → Plane → ℝ,
      (∀ i, Measurable (φ i) ∧ IsPeriodic l (φ i) ∧ ∀ x, |φ i x| ≤ 1) →
    ∀ f : Fin m → Plane → ℝ,
      (∀ i, Measurable (f i) ∧ IsPeriodic l (f i) ∧
        (∀ x, f i x ∈ Set.Icc (0 : ℝ) U) ∧
        (∫ x, f i x ∂observationFreeLaw T (index i)) = 1) →
    ∀ (Υ : (Fin m → ℝ) → ℝ) (Q : MvPolynomial (Fin m) ℝ), Measurable Υ →
      let μ := observationInputLaw μ P
      let Z := fun z i => ∫ x, f i x ∂observationMaximiser η d v ξ T z (index i)
      MemLp (fun z => Υ (Z z)) 4 μ →
      (∫⁻ z, ‖Υ (Z z)‖ₑ ^ (4 : ℕ) ∂μ) ≤ ENNReal.ofReal (U ^ (4 : ℕ)) →
      Q.totalDegree ≤ 2 * k + 1 → (∀ p, |Q.coeff p| ≤ U) →
      (∀ z, ‖z - 1‖ ≤ 1 / 2 → |Υ z - MvPolynomial.eval z Q| ≤ U * ‖z - 1‖ ^ (2*k+2)) →
      let err := fun z => (Υ (Z z) - MvPolynomial.eval (Z z) Q) *
        observationSampleIntegral η d v ξ T a (fun X => ∏ i, φ i (X i)) z
      Integrable err μ ∧ |∫ z, err z ∂μ| ≤ C * U ^ C * referenceCoupling η d v ^ (k + 1)

end KPZ
