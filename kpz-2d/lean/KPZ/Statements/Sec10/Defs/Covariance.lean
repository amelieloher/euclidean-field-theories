module

public import KPZ.Defs.StationaryLaw
public import KPZ.Defs.Growth
public import Mathlib.Probability.Moments.Covariance

/-! # Mean conditional covariance of the smoothed stationary height -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- Mean covariance of two smoothed heights at time t, conditional on their stationary input.
Lemma 8.12, Section 10.5. Integrate over the stationary law after
taking the covariance over the future noise at fixed initial height, as for `condVariance`.
The smoothing duration b and both spatial positions are explicit. -/
def stationaryMeanCovariance (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞}
    (μ : Measure Height) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ)
    (t b : ℝ) (x y : Plane) : ℝ :=
  ∫ h, cov[fun ω => smoothedHeight b (flow η d v ξ 0 t h ω) x,
    fun ω => smoothedHeight b (flow η d v ξ 0 t h ω) y; P] ∂μ

end KPZ
