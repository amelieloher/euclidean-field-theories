module

public import KPZChallenges.Weak.SolutionBasic
import KPZ.Frozen.Weak.TheoremA
import KPZ.Frozen.Weak.TheoremB

/-!
# The main theorems of paper 1

The two presentations of the equation use the same functions, measures and limits. The translations below identify
their mollifiers and transport the white noise and stationarity conditions; every measurement of Definition 1.1 and
Section 3.2 of paper 1 is then the same number in both. This gives the two statements from the theorems
`KPZ.Weak.theoremA` and `KPZ.Weak.theoremB` of the KPZ library.
-/

namespace KPZChallenges.Weak

open MeasureTheory
open scoped ENNReal

namespace Bridge

/-- The library mollifier with the same function and properties. -/
def toMollifier (η : Mollifier) : KPZ.Mollifier :=
  ⟨η.toFun, η.contDiff, η.radial, η.nonneg, η.integral_eq_one, η.support_subset⟩

section Noise

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
  (ξ : NoiseSpace l → Ω → ℝ) (P : Measure Ω)

/-- Both definitions of white noise impose the same four conditions. -/
theorem isWhiteNoise_iff : IsWhiteNoise l ξ P ↔ KPZ.IsWhiteNoise l ξ P := by
  constructor <;> rintro ⟨hm, hg, hz, hc⟩ <;> exact ⟨hm, hg, hz, hc⟩

/-- Regularity tests continuity along the same smooth families. -/
theorem isRegularWhiteNoise_iff :
    IsRegularWhiteNoise l ξ P ↔ KPZ.IsRegularWhiteNoise l ξ P := by
  constructor
  · intro h
    exact ⟨(isWhiteNoise_iff ξ P).mp h.toIsWhiteNoise, h.continuous_smooth⟩
  · intro h
    exact ⟨(isWhiteNoise_iff ξ P).mpr h.toIsWhiteNoise, h.continuous_smooth⟩

end Noise

section Stationarity

variable (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞}
variable {Ω : Type*} (ξ : NoiseSpace l → Ω → ℝ)

/-- Both presentations give the same flow of heights. -/
theorem flow_eq (s t : ℝ) (h : Height) (ω : Ω) :
    flow η d v ξ s t h ω = KPZ.flow (toMollifier η) d v ξ s t h ω := rfl

/-- Stationarity of a law under the height flow is preserved by translation. -/
theorem isStationaryLaw_iff (l : ℝ≥0∞) (μ : Measure Height) :
    IsStationaryLaw η d v l μ ↔ KPZ.IsStationaryLaw (toMollifier η) d v l μ := by
  simp only [IsStationaryLaw, KPZ.IsStationaryLaw, isRegularWhiteNoise_iff, flow_eq]
  rfl

end Stationarity

section Measurements

variable (η : Mollifier)
variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]

/-- The running coupling is the same function of the strength and the radii. -/
theorem runningCoupling_eq (v ε R : ℝ) :
    runningCoupling η v ε R = KPZ.Weak.runningCoupling (toMollifier η) v ε R := rfl

/-- The effective diffusivity is the same functional of the law. -/
theorem spread_eq (μ : Measure Height) : spread μ = KPZ.spread μ := rfl

variable (μ : Measure Height) (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ)

/-- The variance measures the same flow under the same laws. -/
theorem pointVariance_eq (d v : ℝ) :
    pointVariance η d v μ P ξ = KPZ.Weak.pointVariance (toMollifier η) d v μ P ξ := rfl

/-- The spatial average gives the same effective noise. -/
theorem measuredNoise_eq (d v : ℝ) :
    measuredNoise η d v μ P ξ = KPZ.Weak.measuredNoise (toMollifier η) d v μ P ξ := rfl

/-- The effective coupling is preserved by translation. -/
theorem measuredCoupling_eq (d v : ℝ) :
    measuredCoupling η d v μ P ξ = KPZ.Weak.measuredCoupling (toMollifier η) d v μ P ξ := rfl

/-- The effective noise read from the dynamics is preserved by translation. -/
theorem dynamicNoise_eq (d v τ : ℝ) :
    dynamicNoise η d v τ μ P ξ = KPZ.Weak.dynamicNoise (toMollifier η) d v τ μ P ξ := rfl

/-- The effective nonlinearity is preserved by translation. -/
theorem dynamicNonlinearity_eq (d v τ s : ℝ) :
    dynamicNonlinearity η d v τ μ P ξ s =
      KPZ.Weak.dynamicNonlinearity (toMollifier η) d v τ μ P ξ s := rfl

/-- The second effective coupling is the same for each rate. -/
theorem dynamicCoupling_eq (d v τ s N : ℝ) :
    dynamicCoupling η d v τ μ P ξ s N =
      KPZ.Weak.dynamicCoupling (toMollifier η) d v τ μ P ξ s N := rfl

/-- The two rate conditions compare the same ratio with the same function of the rate. -/
theorem isDynamicRate_iff (d v τ N : ℝ) :
    IsDynamicRate η d v τ μ P ξ N ↔ KPZ.Weak.IsDynamicRate (toMollifier η) d v τ μ P ξ N :=
  Iff.rfl

/-- The small-strength limit of the asymmetry is the same along the same stationary laws. -/
theorem isAsymmetryLimit_iff (d τ s : ℝ) :
    IsAsymmetryLimit η d τ P ξ s ↔ KPZ.Weak.IsAsymmetryLimit (toMollifier η) d τ P ξ s := by
  simp only [IsAsymmetryLimit, KPZ.Weak.IsAsymmetryLimit, isStationaryLaw_iff]
  rfl

/-- The same limit works uniformly over the same noises. -/
theorem hasUniformAsymmetryLimit_iff (τ c C : ℝ) (s : ℝ → ℝ≥0∞ → ℝ) :
    HasUniformAsymmetryLimit η τ c C s ↔
      KPZ.Weak.HasUniformAsymmetryLimit (toMollifier η) τ c C s := by
  simp only [HasUniformAsymmetryLimit, KPZ.Weak.HasUniformAsymmetryLimit,
    isRegularWhiteNoise_iff, isAsymmetryLimit_iff]
  rfl

end Measurements
end Bridge

open Bridge

/-- **Theorem A** of paper 1: the measurements, the coupling and its flow at weak coupling. -/
public theorem theoremA : TheoremA.Stmt := by
  intro η
  simp only [isStationaryLaw_iff, isRegularWhiteNoise_iff, runningCoupling_eq, spread_eq,
    pointVariance_eq, measuredNoise_eq, measuredCoupling_eq]
  exact KPZ.Weak.theoremA (toMollifier η)

/-- **Theorem B** of paper 1: the coupling read from the dynamics follows the same flow. -/
public theorem theoremB : TheoremB.Stmt := by
  intro η
  simp only [hasUniformAsymmetryLimit_iff, isStationaryLaw_iff, isRegularWhiteNoise_iff,
    runningCoupling_eq, isDynamicRate_iff, dynamicCoupling_eq, dynamicNoise_eq,
    dynamicNonlinearity_eq]
  exact KPZ.Weak.theoremB (toMollifier η)

end KPZChallenges.Weak
