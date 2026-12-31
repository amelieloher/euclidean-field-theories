module

public import KPZ.Defs.Measurements

/-!
# The scalar measurements at a general law of observation times

The original paper (`paper/sections/02-setting.tex:42-55`, Definition 2.1)
averages the conditional variances over an independent observation time with the law β of
`min(1, Exp(1))` (`KPZ.observationTimeLaw`). Papers 1 and 2 observe at the single time
t = R², which is t = 1 in units of R. Here the point variance, the noise and the coupling of
`KPZ.Defs.Measurements` are defined for an arbitrary law ν of observation times. The
measurements of the original paper are the instance ν = β (by `rfl`, `KPZ.Observation.pointVariance_beta`
and its companions), and the paper-1 measurements the instance ν = δ₁
(`KPZ.Defs.Observation.Weak`).

The normalisations are those of the original paper with β replaced by ν:
b_ν = ∫ K_t(0) ν(dt), with K_t = `linearSmoothedCovariance η d l t`, and c_ν = ∫ t ν(dt).
For ν = δ₁ they are K_1(0) and 1.

`IsObservationLaw T ν` collects what the proofs use of a law of observation times: it is a
probability measure, and almost every time lies in (0, T]. The scalar measurements use T = 1.
The dynamic measurements at a short time τ (β_τ, the image of β under t ↦ τ t, or δ_τ) use
T = τ.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Observation

/-- A law of observation times in (0, T]: a probability measure on ℝ under which almost every
time lies in (0, T]. Examples: β (T = 1), β_τ and δ_τ (T = τ > 0), δ₁ (T = 1). -/
structure IsObservationLaw (T : ℝ) (ν : Measure ℝ) : Prop where
  /-- ν is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure ν
  /-- Almost every observation time lies in (0, T]. -/
  ae_mem : ∀ᵐ t ∂ν, t ∈ Set.Ioc 0 T

/-- The normalisation b_ν = ∫ K_t(0) ν(dt) of the point variance; for ν = β it is
`KPZ.pointVarianceNormalization` (Definition 2.1 of the original paper), for ν = δ₁ it is K_1(0). -/
def pointVarianceNormalization (ν : Measure ℝ) (η : Mollifier) (d : ℝ) (l : ℝ≥0∞) : ℝ :=
  ∫ t, linearSmoothedCovariance η d l t 0 ∂ν

/-- The mean observation time c_ν = ∫ t ν(dt); for ν = β it is `KPZ.meanObservationTime`. -/
def meanTime (ν : Measure ℝ) : ℝ := ∫ t, t ∂ν

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]

/-- The point variance at radius R observed at the law ν (original paper, (2.8), with β replaced by
ν): b_ν⁻¹ ∫ E[Var[F_1(H_t, 0) | H_0]] ν(dt). -/
def pointVariance (ν : Measure ℝ) (η : Mollifier) (d v : ℝ) (μ : Measure Height)
    (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) : ℝ :=
  (pointVarianceNormalization ν η d l)⁻¹ * ∫ t, ∫ h,
    condVariance η d v P ξ t (fun h => smoothedHeight 1 h 0) h ∂μ ∂ν

/-- The noise measurement at radius R observed at the law ν (original paper, (2.9), with β replaced
by ν): (l²/c_ν) ∫ E[Var[⟨F_1(H_t, ·)⟩ | H_0]] ν(dt). -/
def measuredNoise (ν : Measure ℝ) (η : Mollifier) (d v : ℝ) (μ : Measure Height)
    (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) : ℝ :=
  l.toReal ^ 2 / meanTime ν * ∫ t, ∫ h,
    condVariance η d v P ξ t (fun h => cellMean l (smoothedHeight 1 h)) h ∂μ ∂ν

/-- The measured coupling at radius R observed at the law ν, with the normalisation of the original paper,
Q/(2π N³). Paper 1 drops the factor 2π (`KPZ.Weak.measuredCoupling`). -/
def measuredCoupling (ν : Measure ℝ) (η : Mollifier) (d v : ℝ) (μ : Measure Height)
    (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) : ℝ :=
  measuredNoise ν η d v μ P ξ / (2 * Real.pi * spread μ ^ 3)

end KPZ.Observation
