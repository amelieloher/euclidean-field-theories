module

public import KPZ.Defs.StationaryLaw
public import KPZ.Defs.ValueAlong

/-! The three scalar measurements and their covariance normalisation (Section 2). -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- The law of the minimum of one and a mean-one exponential variable, including the atom at
one (Section 2.1). The independent observation time is integrated against its law. -/
def observationTimeLaw : Measure ℝ :=
  (volume.restrict (Set.Ioo 0 1)).withDensity (fun t => ENNReal.ofReal (Real.exp (-t))) +
    ENNReal.ofReal (Real.exp (-1)) • Measure.dirac 1

/-- The image of the observation-time law under multiplication by τ (Section 3.1). -/
def scaledObservationTimeLaw (τ : ℝ) : Measure ℝ :=
  observationTimeLaw.map (fun t => τ * t)

/-- The linear covariance per unit noise strength of two smoothed heights
(Section 6.5). The planar convolution integral periodises the heat kernel,
equivalently periodising both kernels and integrating over a cell. -/
def linearSmoothedCovariance (η : Mollifier) (d : ℝ) (l : ℝ≥0∞) (t : ℝ) (y : Plane) : ℝ :=
  ∫ r in (0 : ℝ)..t, ∫ z,
    rescale d η.autocorr z * periodize l (heatKernel (2 * (1 + r))) (y - z)

/-- The normalisation b_{d,l} for the point variance (Definition 2.1). -/
def pointVarianceNormalization (η : Mollifier) (d : ℝ) (l : ℝ≥0∞) : ℝ :=
  ∫ t, linearSmoothedCovariance η d l t 0 ∂observationTimeLaw

/-- The normalisation c_β for the spatially averaged variance (Definition 2.1). -/
def meanObservationTime : ℝ := ∫ t, t ∂observationTimeLaw

/-- The spread at radius R, where d = ε/R and l = L/R (Definition 2.1, (2.7)).
The maximiser on the plane is the prescribed Gaussian lift. -/
def spread (μ : Measure Height) : ℝ :=
  (Real.log 2)⁻¹ * ∫ s in (1 : ℝ)..2,
    (∫ h, ∫ y, ‖y‖ ^ 2 / (2 * s) ∂maximiser s h 0 ∂μ) / s

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]

/-- The point variance at radius R (Definition 2.1, (2.8)).
The inner variance uses the noise law with the initial height held fixed. -/
def pointVariance (η : Mollifier) (d v : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) : ℝ :=
  (pointVarianceNormalization η d l)⁻¹ * ∫ t, ∫ h,
    condVariance η d v P ξ t (fun h => smoothedHeight 1 h 0) h ∂μ
    ∂observationTimeLaw

/-- The noise measurement at radius R (Definition 2.1, (2.9)).
The spatial average is taken before computing the conditional variance. -/
def measuredNoise (η : Mollifier) (d v : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) : ℝ :=
  l.toReal ^ 2 / meanObservationTime * ∫ t, ∫ h,
    condVariance η d v P ξ t (fun h => cellMean l (smoothedHeight 1 h)) h
    ∂μ ∂observationTimeLaw

/-- The measured coupling at radius R (Definition 2.1). -/
def measuredCoupling (η : Mollifier) (d v : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) : ℝ :=
  measuredNoise η d v μ P ξ / (2 * Real.pi * spread μ ^ 3)

end KPZ
