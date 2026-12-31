module

public import KPZ.Defs.Observation.Measurements

/-!
# The measurements of paper 1 (KPZ-weak, Definition 1.1)

`paper-weak/sections/01-introduction.tex:107-118`, Definition 1.1 (`d.measurements`): for
ε ≤ R ≤ L,

* N_R = (1/log 2) ∫_{R²}^{2R²} E[∫ |y|²/(2s) m_s(y) dy] ds/s,
* V_R = E[Var[F_{R²}(H_{R²}, 0) | H_0]] / ∫_{R²}^{2R²} (ρ_ε ∗ p_{2s})(0) ds,
* Q_R = (L²/R²) E[Var[⟨F_{R²}(H_{R²}, ·)⟩ | H_0]],
* g_R = Q_R / N_R³.

As in the original paper and the Lean statements, the measurements are written in units of R: cutoff
d = ε/R, side l = L/R, and the observation time R² becomes 1. Then the denominator of V_R is
∫_0^1 (ρ_d ∗ p_{2(1+r)})(0) dr = `linearSmoothedCovariance η d l 1 0` (periodised, as the paper
says of kernels acting on torus functions, `01-introduction.tex:105`), and L²/R² = l². The
spread N_R is unchanged from the original paper (`KPZ.spread`). These are the instances ν = δ₁ of
`KPZ.Observation.pointVariance` and `KPZ.Observation.measuredNoise`
(`KPZ.Weak.pointVariance_eq_dirac`, `KPZ.Weak.measuredNoise_eq_dirac`). The coupling has no factor
2π, so g_R = 2π · `KPZ.Observation.measuredCoupling (dirac 1)` (`KPZ.Weak.measuredCoupling_eq`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Weak

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]

/-- The variance V_R of paper 1 ((e.V), `01-introduction.tex:111`) in units of R: the mean
conditional variance of the smoothed height at the origin after one unit of time, divided by
K_1(0) = ∫_0^1 (ρ_d ∗ p_{2(1+r)})(0) dr. -/
def pointVariance (η : Mollifier) (d v : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) : ℝ :=
  (linearSmoothedCovariance η d l 1 0)⁻¹ *
    ∫ h, condVariance η d v P ξ 1 (fun h => smoothedHeight 1 h 0) h ∂μ

/-- The effective noise Q_R of paper 1 ((e.Q), `01-introduction.tex:112`) in units of R:
l² times the mean conditional variance of the torus average of the smoothed height after one
unit of time. -/
def measuredNoise (η : Mollifier) (d v : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) : ℝ :=
  l.toReal ^ 2 * ∫ h, condVariance η d v P ξ 1 (fun h => cellMean l (smoothedHeight 1 h)) h ∂μ

/-- The effective coupling g_R = Q_R/N_R³ of paper 1 ((e.g), `01-introduction.tex:116`); the original paper
had Q/(2π N³). -/
def measuredCoupling (η : Mollifier) (d v : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) : ℝ :=
  measuredNoise η d v μ P ξ / spread μ ^ 3

/-- The running coupling u_R of paper 1 by its formula (e.u) (`01-introduction.tex:137-140`):
1/u_R = 1/u_ε − (2π)⁻¹ log(R/ε), with u_ε = `cutoffCoupling η v` the disk-problem value of
Section 5. The paper uses u_R only where the right side is positive; a hypothesis 0 < u_R
(with Lean's x⁻¹, 0 < x⁻¹ ↔ 0 < x) includes this. -/
def runningCoupling (η : Mollifier) (v ε R : ℝ) : ℝ :=
  (1 / cutoffCoupling η v - (2 * Real.pi)⁻¹ * Real.log (R / ε))⁻¹

end KPZ.Weak
