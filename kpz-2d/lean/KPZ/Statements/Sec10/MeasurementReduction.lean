module

public import KPZ.Defs.Measurements
public import KPZ.Statements.Sec10.Defs.Covariance

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations

/-- The observation time of Definition 2.1 (Section 2.1), as used in the proofs of
Proposition 10.9 and Lemma 10.10. The paper takes the minimum of one and an independent
mean-one exponential variable. Its law has mass one on [0,1], with an atom
e⁻¹ at one, and has strictly positive first moment c_β. Independence is
implemented by integrating against the law. -/
def ObservationTimeLawFacts.Stmt : Prop :=
  IsProbabilityMeasure observationTimeLaw ∧
  observationTimeLaw (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
  observationTimeLaw ({1} : Set ℝ) = ENNReal.ofReal (Real.exp (-1)) ∧
  Integrable (fun t : ℝ => t) observationTimeLaw ∧ 0 < meanObservationTime

/-- Uniform point-variance normalization (Section 10.6).
The paper states c ≤ b_(d,l) ≤ C for d≤1 and l≥1. Here d is a positive cutoff
and l a finite side in the observation units. The covariance in time integrated
in the denominator is integrable. -/
def PointVarianceNormalizationBounds.Stmt : Prop :=
  ∀ η : Mollifier, ∃ c C : ℝ, 0 < c ∧
    ∀ (d : ℝ) (l : ℝ≥0∞), 0 < d → d ≤ 1 → 1 ≤ l → l < ⊤ →
      Integrable (fun t => linearSmoothedCovariance η d l t 0) observationTimeLaw ∧
      c ≤ pointVarianceNormalization η d l ∧ pointVarianceNormalization η d l ≤ C

/-- Variance of the spatial average (Section 10.6).
The paper averages the covariance over two points and uses translation
invariance after expectation over H₀. The conditional variance of the cell
average, integrated over the explicit stationary law, is l⁻² times the
integral of the mean conditional covariance with the first point fixed at 0.
The cell integrals and the outer variance are integrable. -/
def StationaryMeanCellVariance.Stmt : Prop :=
  ∀ (η : Mollifier) (l : ℝ≥0∞), l < ⊤ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ (d v : ℝ), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l →
  ∀ (μ : Measure Height), IsStationaryLaw η d v l μ →
  ∀ (t b : ℝ), 0 ≤ t → 0 < b →
    let Φ := fun h : Height => cellMean l (smoothedHeight b h)
    let κ := stationaryMeanCovariance η d v μ P ξ t b 0
    IntegrableOn κ (cell l) ∧ Integrable (condVariance η d v P ξ t Φ) μ ∧
    (∀ᵐ h ∂μ, MemLp (fun ω => Φ (flow η d v ξ 0 t h ω)) 2 P) ∧
    (∫ h, condVariance η d v P ξ t Φ h ∂μ) =
      (l.toReal ^ 2)⁻¹ * (∫ z in cell l, κ z)

/-- The three measurements in time-one units ((10.20) in Section 10.6).
Length is divided by √T and time by T.
The three equations use the shared measurements at the smaller cutoff and
side, with the input law carried by height dilation and any regular driving
noise in the new units. The right sides use exit units, including the cell
in the spatial covariance integral. The time and space integrands in the
covariance equations and the spread integral carry their integrability. -/
def StrongMeasurementsInUnits.Stmt : Prop :=
  ∀ (η : Mollifier) (l l' : ℝ≥0∞), l < ⊤ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (ξ' : NoiseSpace l' → Ω' → ℝ), IsRegularWhiteNoise l' ξ' P' →
  ∀ (d v : ℝ), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l →
  ∀ (μ : Measure Height), IsStationaryLaw η d v l μ →
  ∀ T : ℝ, 1 ≤ T → l' = l / ENNReal.ofReal (Real.sqrt T) →
    let d' := d / Real.sqrt T
    let μ' := μ.map (fun h : Height => h.comp ⟨fun x => Real.sqrt T • x, by fun_prop⟩)
    let N := fun s : ℝ => (∫ h, ∫ x, ‖x‖ ^ 2 / (2 * T * s)
      ∂maximiser (T * s) h 0 ∂μ) / s
    let κ := fun (t : ℝ) (z : Plane) => stationaryMeanCovariance η d v μ P ξ (T * t) T 0 z
    IsStationaryLaw η d' v l' μ' ∧
    (∀ s ∈ Set.Icc (1 : ℝ) 2,
      (∀ᵐ h : Height ∂μ, Integrable (fun x => ‖x‖ ^ 2) (maximiser (T * s) h 0)) ∧
      Integrable (fun h : Height => ∫ x, ‖x‖ ^ 2 ∂maximiser (T * s) h 0) μ) ∧
    IntervalIntegrable N volume 1 2 ∧
    Measurable (Function.uncurry κ) ∧
    Integrable (fun t => κ t 0) observationTimeLaw ∧
    Integrable (Function.uncurry κ) (observationTimeLaw.prod (volume.restrict (cell l))) ∧
    spread μ' = (Real.log 2)⁻¹ * (∫ s in (1 : ℝ)..2, N s) ∧
    pointVariance η d' v μ' P' ξ' =
      (pointVarianceNormalization η d' l')⁻¹ * (∫ t, κ t 0 ∂observationTimeLaw) ∧
    measuredNoise η d' v μ' P' ξ' =
      (meanObservationTime * T)⁻¹ * (∫ t, (∫ z in cell l, κ t z) ∂observationTimeLaw)

end KPZ.Foundations
