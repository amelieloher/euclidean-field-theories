module

public import KPZ.Statements.Sec10.Defs.Covariance
public import KPZ.Defs.MatrixMeasurements
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-! Measurability and integrability of the scalar and ordered matrix measurements. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.Foundations

/-- The conditional covariance and time integrals in Section 6.5, Lemmas 6.10 and 7.4,
and Propositions 6.11 and 7.5, together with the time integrals of bounded matrix tests.
The integrability of the covariance is at fixed cutoff and period. The uniform spatial
estimate subsequently comes from the decay lemma. Test invariance under additive constants
allows the centred stationary marginal to be used in the diagonal identity. -/
def StationaryMeasurementIntegrals.Stmt : Prop :=
  ∀ (η : Mollifier) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    1 ≤ l → l < ⊤ → ∀ d ∈ Set.Ioc (0 : ℝ) 1, ∀ v : ℝ, 0 < v →
    ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
    let H := fun t (z : Height × Ω) => flow η d v ξ 0 t z.1 z.2
    (∀ t : ℝ, 0 ≤ t → ∀ b : ℝ, 0 < b →
      (∀ y, MemLp (fun z => smoothedHeight b (H t z) y) 2 (μ.prod P)) ∧
      MemLp (fun z => cellMean l (smoothedHeight b (H t z))) 2 (μ.prod P)) ∧
    (∀ b T : ℝ, 0 < b → 0 ≤ T →
      let κ := fun t y => stationaryMeanCovariance η d v μ P ξ t b 0 y
      Measurable (fun z : Set.Icc (0 : ℝ) T × Plane => κ z.1 z.2) ∧
      Integrable (fun t => κ t 0) (scaledObservationTimeLaw T) ∧
      Integrable (Function.uncurry κ) ((scaledObservationTimeLaw T).prod (volume.restrict (cell l))) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ y : Plane,
        let diff := fun (x : Plane) (z : Height × (Ω × Ω)) =>
          smoothedHeight b (H t (z.1, z.2.1)) x - smoothedHeight b (H t (z.1, z.2.2)) x
        Integrable (fun z => diff 0 z * diff y z) (μ.prod (P.prod P)) ∧
        2 * κ t y = ∫ z, diff 0 z * diff y z ∂μ.prod (P.prod P)) ∧
    ∀ τ ∈ Set.Ioc (0 : ℝ) 1, ∀ V V' : Height → ℝ, Measurable V → Measurable V' →
      (∃ M : ℝ, ∀ h : Height, IsPeriodic l h → |V h| ≤ M ∧ |V' h| ≤ M) →
      (∀ h : Height, IsPeriodic l h → ∀ c : ℝ, V (h + ContinuousMap.const Plane c) = V h) →
      Integrable (fun z : ℝ × (Height × Ω) => V' z.2.1 * (V z.2.1 - V (H z.1 z.2)))
        ((scaledObservationTimeLaw τ).prod (μ.prod P)) ∧
      energyPairing η d v τ μ P ξ V V =
        ∫ z : ℝ × (Height × Ω), (V (H z.1 z.2) - V z.2.1) ^ 2
          ∂(scaledObservationTimeLaw τ).prod (μ.prod P)

/-- Conditional prediction as an L² class on the endpoint law (Section 7.5, the proof of
Proposition 7.6).
It is the adjoint of the measure-preserving pullback, so the same operator gives both
predictions and the stationary transition by composing with the other endpoint's pullback. -/
def ConditionalPredictionLp.Stmt : Prop :=
  ∀ (Ω A : Type) [_mΩ : MeasurableSpace Ω] [mA : MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure A) (X : Ω → A),
    MeasurePreserving X P μ →
    ∃ B : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 μ, ‖B‖ ≤ 1 ∧
      ∀ f : Lp ℝ 2 P,
        (fun ω => B f (X ω)) =ᵐ[P] condExp (mA.comap X) P (fun ω => f ω) ∧
        ∀ g : Lp ℝ 2 μ,
          Integrable (fun ω => f ω * g (X ω)) P ∧
          ⟪B f, g⟫_ℝ = ∫ ω, f ω * g (X ω) ∂P

end KPZ.Foundations
