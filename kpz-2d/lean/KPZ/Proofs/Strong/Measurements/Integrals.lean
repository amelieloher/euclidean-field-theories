module

public import KPZ.Defs.Observation.Weak

/-!
# The mean conditional variances at one observation time

For a law `μ` of the initial height and an observation time `t` (in units of the radius), the two
numbers whose normalisations are the variance `V_R` and the noise measurement `Q_R`: the mean
conditional variance of the smoothed height at the origin, and `l²` times that of its torus
average. At `t = 1` they give the single-time measurements of paper 1, Definition 1.1, which are
those of paper 2, Definition 1.2 (`KPZ.Weak.pointVariance`, `KPZ.Weak.measuredNoise`;
`pointVariance_eq`, `measuredNoise_eq`). Proof-internal abbreviations.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Strong.MeasurementsProof

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]

/-- `E[Var[F_1(H_t, 0) | H_0]]` for `H_0 ∼ μ`. -/
def pointIntegral (η : Mollifier) (d v : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ h, condVariance η d v P ξ t (fun h => smoothedHeight 1 h 0) h ∂μ

/-- `l² E[Var[⟨F_1(H_t, ·)⟩ | H_0]]` for `H_0 ∼ μ`. -/
def cellIntegral (η : Mollifier) (d v : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) (t : ℝ) : ℝ :=
  l.toReal ^ 2 * ∫ h, condVariance η d v P ξ t (fun h => cellMean l (smoothedHeight 1 h)) h ∂μ

theorem pointVariance_eq (η : Mollifier) (d v : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) :
    Weak.pointVariance η d v μ P ξ =
      (linearSmoothedCovariance η d l 1 0)⁻¹ * pointIntegral η d v μ P ξ 1 := rfl

theorem measuredNoise_eq (η : Mollifier) (d v : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) :
    Weak.measuredNoise η d v μ P ξ = cellIntegral η d v μ P ξ 1 := rfl

end KPZ.Strong.MeasurementsProof
