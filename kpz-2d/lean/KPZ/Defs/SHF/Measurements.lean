module

public import KPZ.Defs.SHF.MeasureOps
public import KPZ.Defs.SHF.Parameters
public import KPZ.Defs.ValueAlong

/-!
# The measurements of a stationary measure of the flow (SHF paper, Definition 1.1)

Source: `paper-shf/sections/01-introduction.tex:114-121` (Definition 1.1, `d.meas`).

For two futures `ν^1, ν^2` of one measure `ν_0` (`KPZ.SHF.IsTwoFutures`), `R > 0`, `T = R²`:
* `limitSpreadENN P ν₀ R = 𝒩_R = (log 2)⁻¹ ∫_T^{2T} E[∫ |y|²/(2s) m^0_s(ν₀; dy)] ds/s`, in
  `[0, ∞]`, and `limitSpread` its real value;
* `futureCovariance P ν1 ν2 T y = κ_T(y) = ½ E[(F_T(ν1,0) - F_T(ν2,0))(F_T(ν1,y) - F_T(ν2,y))]`,
  where `ν^i` are the measures at the time `T`;
* `limitVariance = 𝒱_R = (4π/log 2) κ_T(0)`, `limitNoise = 𝒬_R = T⁻¹ ∫ κ_T(y) dy`,
  `limitCoupling = g_R = 𝒬_R/𝒩_R³`.

The measurements of the mollified equation, of which Theorem B(i) says these are the limits,
are those of paper 1 at the single observation time: in units of `R`,
`KPZ.spread`, `KPZ.Weak.pointVariance`, `KPZ.Weak.measuredNoise`, `KPZ.Weak.measuredCoupling`
(`KPZ.Defs.Observation.Weak`). In the SHF paper `Q^{(k)} = T⁻¹ ∫_{cell} κ^{(k)}`
(`05-coupling.tex`), which is `l² E[Var[⟨F_1(H_1, ·)⟩ | H_0]]` in units of `R` by the
translation invariance of the stationary law on the torus.

For the mollified equation, `prelimitCovariance η d v μ P ξ T y` is
`κ_T(y) = E[Cov[F_T(H_T, 0), F_T(H_T, y) | H_0]]` ((e.kappa.k), `05-coupling.tex:30-43`) for the
stationary law `μ` of `H_0`, written by polarisation with `KPZ.condVariance`. In units of `R`
it is evaluated at `T = 1`, at the point `y/R`.

Departures from print: the expectations of `κ_T` are Bochner integrals (Theorem B(i) states
their integrability); `𝒩_R` is a lower integral, whose finiteness is Theorem B(i).
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.SHF

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `𝒩_R = (log 2)⁻¹ ∫_{R²}^{2R²} E[∫ |y|²/(2s) m^0_s(ν₀; dy)] ds/s` in `[0, ∞]`. -/
def limitSpreadENN (P : Measure Ω) (ν₀ : Ω → Measure Plane) (R : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.log 2)⁻¹ * ∫⁻ s in Set.Icc (R ^ 2) (2 * R ^ 2),
    (∫⁻ ω, ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2 / (2 * s)) ∂(measureMaximiser s (ν₀ ω) 0) ∂P) /
      ENNReal.ofReal s

/-- `𝒩_R` as a real number. -/
def limitSpread (P : Measure Ω) (ν₀ : Ω → Measure Plane) (R : ℝ) : ℝ :=
  (limitSpreadENN P ν₀ R).toReal

/-- `κ_T(y) = ½ E[(F_T(ν1,0) - F_T(ν2,0))(F_T(ν1,y) - F_T(ν2,y))]` for the measures `ν^i` of two
futures at the time `T`. -/
def futureCovariance (P : Measure Ω) (ν1 ν2 : Ω → Measure Plane) (T : ℝ) (y : Plane) : ℝ :=
  (1 / 2) * ∫ ω, (measureHeight T (ν1 ω) 0 - measureHeight T (ν2 ω) 0) *
    (measureHeight T (ν1 ω) y - measureHeight T (ν2 ω) y) ∂P

/-- `𝒱_R = (4π/log 2) κ_{R²}(0)`, for the measures of two futures at the time `R²`. -/
def limitVariance (P : Measure Ω) (ν1 ν2 : Ω → Measure Plane) (R : ℝ) : ℝ :=
  4 * Real.pi / Real.log 2 * futureCovariance P ν1 ν2 (R ^ 2) 0

/-- `𝒬_R = R⁻² ∫ κ_{R²}(y) dy`, for the measures of two futures at the time `R²`. -/
def limitNoise (P : Measure Ω) (ν1 ν2 : Ω → Measure Plane) (R : ℝ) : ℝ :=
  (R ^ 2)⁻¹ * ∫ y, futureCovariance P ν1 ν2 (R ^ 2) y

/-- `g_R = 𝒬_R/𝒩_R³`. -/
def limitCoupling (P : Measure Ω) (ν₀ ν1 ν2 : Ω → Measure Plane) (R : ℝ) : ℝ :=
  limitNoise P ν1 ν2 R / limitSpread P ν₀ R ^ 3

/-- `κ_T(y) = E[Cov[F_T(H_T, 0), F_T(H_T, y) | H_0]]` for the mollified equation with
`H_0 ∼ μ` ((e.kappa.k)), by polarisation:
`Cov[X, Y] = (Var[X + Y] - Var[X - Y])/4`. -/
def prelimitCovariance (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞} (μ : Measure Height)
    (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) (T : ℝ) (y : Plane) : ℝ :=
  ∫ h, (condVariance η d v P ξ T (fun h' => smoothedHeight T h' 0 + smoothedHeight T h' y) h -
    condVariance η d v P ξ T (fun h' => smoothedHeight T h' 0 - smoothedHeight T h' y) h) / 4 ∂μ

end KPZ.SHF
