module

public import KPZChallenges.Strong.SolutionBasic
import KPZ.Frozen.Strong.TheoremA
import KPZ.Frozen.Strong.TheoremB
import KPZ.Frozen.Strong.AllScales
import KPZ.Frozen.Strong.TheoremC
import KPZ.Frozen.Strong.NegativeVelocity
import KPZ.Frozen.Strong.BoxPlane

/-!
# The main results of paper 2 (strong coupling)

The challenge and the library use the same functions, measures and limits. The translations below identify their
mollifiers and prelimit data and transport the white noise, stationarity and convergence conditions; the quantities
(the size `A`, the measurements, the velocity, the gain) are the same by definition (the `_eq` lemmas, all `rfl`). This
gives the six statements from the theorems of the library.
-/

namespace KPZChallenges.Strong

open MeasureTheory Filter
open scoped ENNReal

namespace Bridge

/-- The library mollifier with the same function and properties. -/
def toMollifier (η : Mollifier) : KPZ.Mollifier :=
  ⟨η.toFun, η.contDiff, η.radial, η.nonneg, η.integral_eq_one, η.support_subset⟩

/-- The challenge mollifier with the same function and properties. -/
def ofMollifier (η : KPZ.Mollifier) : Mollifier :=
  ⟨η.toFun, η.contDiff, η.radial, η.nonneg, η.integral_eq_one, η.support_subset⟩

/-- Translating a mollifier to the library and back recovers it. -/
theorem ofMollifier_toMollifier (η : Mollifier) : ofMollifier (toMollifier η) = η := rfl

/-- Translating a library mollifier to the challenge and back recovers it. -/
theorem toMollifier_ofMollifier (η : KPZ.Mollifier) : toMollifier (ofMollifier η) = η := rfl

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

/-- The cutoff potential depends only on the mollifier function. -/
theorem pairPotential_eq : pairPotential η d v = KPZ.pairPotential (toMollifier η) d v := rfl

/-- The noise integrated in time is the same in both presentations. -/
theorem noiseField_eq (s t : ℝ) (x : Plane) (ω : Ω) :
    noiseField η d v ξ s t x ω = KPZ.noiseField (toMollifier η) d v ξ s t x ω := rfl

/-- Both presentations give the same flow of heights. -/
theorem flow_eq (s t : ℝ) (h : Height) (ω : Ω) :
    flow η d v ξ s t h ω = KPZ.flow (toMollifier η) d v ξ s t h ω := rfl

variable [MeasurableSpace Ω] (P : Measure Ω)

/-- Both equations have the same integrated form and solution conditions. -/
theorem isKPZSolution_iff (s : ℝ) (h : Ω → Height) (H : ℝ → Ω → Height) :
    IsKPZSolution η d v ξ P s h H ↔ KPZ.IsKPZSolution (toMollifier η) d v ξ P s h H := by
  constructor <;> intro sol
  · refine ⟨sol.measurable, sol.periodic, sol.initial, sol.continuousOn, sol.contDiff,
      sol.continuousOn_deriv, ?_⟩
    simpa only [← pairPotential_eq η d v, ← noiseField_eq η d v ξ] using sol.equation
  · refine ⟨sol.measurable, sol.periodic, sol.initial, sol.continuousOn, sol.contDiff,
      sol.continuousOn_deriv, ?_⟩
    simpa only [← pairPotential_eq η d v, ← noiseField_eq η d v ξ] using sol.equation

/-- Stationarity of a law under the height flow is preserved by translation. -/
theorem isStationaryLaw_iff (l : ℝ≥0∞) (μ : Measure Height) :
    IsStationaryLaw η d v l μ ↔ KPZ.IsStationaryLaw (toMollifier η) d v l μ := by
  simp only [IsStationaryLaw, KPZ.IsStationaryLaw, isRegularWhiteNoise_iff, flow_eq]
  rfl

/-- Stationary solutions have the same time slices and the same stationary law. -/
theorem isStationarySolution_iff (H : ℝ → Ω → Height) :
    IsStationarySolution η d v ξ P H ↔ KPZ.IsStationarySolution (toMollifier η) d v ξ P H := by
  constructor
  · intro sol
    refine ⟨sol.measurable, fun n => (isKPZSolution_iff η d v ξ P _ _ H).mp (sol.solves n),
      fun t => (isStationaryLaw_iff η d v l _).mp (sol.law t), sol.past, ?_, sol.normalised⟩
    simpa only [flow_eq η d v ξ] using sol.flow
  · intro sol
    refine ⟨sol.measurable, fun n => (isKPZSolution_iff η d v ξ P _ _ H).mpr (sol.solves n),
      fun t => (isStationaryLaw_iff η d v l _).mpr (sol.law t), sol.past, ?_, sol.normalised⟩
    simpa only [← flow_eq η d v ξ] using sol.flow

end Stationarity

section Quantities

variable (η : Mollifier) {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]

/-- The cutoff in units of `R_*` is the library's. -/
theorem starCutoff_eq (v : ℝ) : starCutoff v = KPZ.Strong.starCutoff v := rfl

/-- The length `R_*` is the library's. -/
theorem starRadius_eq (v ε : ℝ) : starRadius v ε = KPZ.Strong.starRadius v ε := rfl

/-- The gain is the library's two-ended height. -/
theorem twoEndedHeight_eq (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ) (s t : ℝ) (x y : Plane) (ω : Ω) :
    twoEndedHeight η d v ξ s t x y ω = KPZ.twoEndedHeight (toMollifier η) d v ξ s t x y ω := rfl

/-- The size `A(T)` of Definition 1.1 is the library's. -/
theorem size_eq (v : ℝ) (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (T : ℝ) :
    size η v P ξ T = KPZ.Strong.size (toMollifier η) v P ξ T := rfl

/-- The distance `𝓇(t)` is the library's. -/
theorem growthRadius_eq (d v : ℝ) (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (t : ℝ) :
    growthRadius η d v P ξ t = KPZ.growthRadius (toMollifier η) d v P ξ t := rfl

/-- The mean gain is the library's. -/
theorem meanHeight_eq (d v : ℝ) (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (t : ℝ) :
    meanHeight η d v P ξ t = KPZ.meanHeight (toMollifier η) d v P ξ t := rfl

/-- The velocity is the library's. -/
theorem velocity_eq (d v : ℝ) (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) :
    velocity η d v P ξ = KPZ.velocity (toMollifier η) d v P ξ := rfl

/-- The spread `N_R` is the library's. -/
theorem spread_eq (μ : Measure Height) : spread μ = KPZ.spread μ := rfl

variable (d v : ℝ) (μ : Measure Height) (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ)

/-- The variance `V_R` is that of paper 1 in the library. -/
theorem pointVariance_eq :
    pointVariance η d v μ P ξ = KPZ.Weak.pointVariance (toMollifier η) d v μ P ξ := rfl

/-- The effective noise `Q_R` is that of paper 1 in the library. -/
theorem measuredNoise_eq :
    measuredNoise η d v μ P ξ = KPZ.Weak.measuredNoise (toMollifier η) d v μ P ξ := rfl

/-- The coupling `g_R` is that of paper 1 in the library. -/
theorem measuredCoupling_eq :
    measuredCoupling η d v μ P ξ = KPZ.Weak.measuredCoupling (toMollifier η) d v μ P ξ := rfl

end Quantities

/-- The window imposes the same bounds on the cutoff and strength. -/
theorem twoSidedWindow_iff (Cw d v : ℝ) :
    TwoSidedWindow Cw d v ↔ KPZ.TwoSidedWindow Cw d v := by
  constructor <;> rintro ⟨hd, hd₁, hv, hvC, habs⟩ <;> exact ⟨hd, hd₁, hv, hvC, habs⟩

section Scales

variable {Cw : ℝ} {η : Mollifier}

/-- The library kernel scale on the same planar and torus probability spaces. -/
def toKernelScale (S : KernelScale Cw) : KPZ.KernelScale Cw where
  Ωp := S.Ωp
  mp := S.mp
  Pp := S.Pp
  probPp := S.probPp
  ξp := S.ξp
  whiteP := (isRegularWhiteNoise_iff S.ξp S.Pp).mp S.whiteP
  side := S.side
  side_ge := S.side_ge
  side_lt := S.side_lt
  Ω := S.Ω
  m := S.m
  P := S.P
  probP := S.probP
  ξ := S.ξ
  white := (isRegularWhiteNoise_iff S.ξ S.P).mp S.white
  d := S.d
  v := S.v
  window := (twoSidedWindow_iff Cw S.d S.v).mp S.window
  T := S.T

/-- The challenge kernel scale on the same planar and torus probability spaces. -/
def ofKernelScale (S : KPZ.KernelScale Cw) : KernelScale Cw where
  Ωp := S.Ωp
  mp := S.mp
  Pp := S.Pp
  probPp := S.probPp
  ξp := S.ξp
  whiteP := (isRegularWhiteNoise_iff S.ξp S.Pp).mpr S.whiteP
  side := S.side
  side_ge := S.side_ge
  side_lt := S.side_lt
  Ω := S.Ω
  m := S.m
  P := S.P
  probP := S.probP
  ξ := S.ξ
  white := (isRegularWhiteNoise_iff S.ξ S.P).mpr S.white
  d := S.d
  v := S.v
  window := (twoSidedWindow_iff Cw S.d S.v).mpr S.window
  T := S.T

/-- The library stationary scale with the same heights and stationary measure. -/
def toStationaryScale (S : StationaryScale η Cw) : KPZ.StationaryScale (toMollifier η) Cw where
  toKernelScale := toKernelScale S.toKernelScale
  H := S.H
  stationary := (isStationarySolution_iff η S.d S.v S.ξ S.P S.H).mp S.stationary
  μ := S.μ
  stationaryMeasure := (isStationaryLaw_iff η S.d S.v S.side S.μ).mp S.stationaryMeasure
  heightLaw := S.heightLaw

/-- The challenge stationary scale with the same heights and stationary measure. -/
def ofStationaryScale (S : KPZ.StationaryScale (toMollifier η) Cw) : StationaryScale η Cw where
  toKernelScale := ofKernelScale S.toKernelScale
  H := S.H
  stationary := (isStationarySolution_iff η S.d S.v S.ξ S.P S.H).mpr S.stationary
  μ := S.μ
  stationaryMeasure := (isStationaryLaw_iff η S.d S.v S.side S.μ).mpr S.stationaryMeasure
  heightLaw := S.heightLaw

/-- Every library stationary scale comes from its challenge translation. -/
theorem toStationaryScale_ofStationaryScale (S : KPZ.StationaryScale (toMollifier η) Cw) :
    toStationaryScale (ofStationaryScale S) = S := rfl

/-- Both kernel scales give the same planar radius. -/
theorem kernelScale_radius_eq (S : KernelScale Cw) :
    S.radius η = (toKernelScale S).radius (toMollifier η) := rfl

/-- Translation preserves the joint scaling of time and torus size. -/
theorem isJointScaling_iff (S : ℕ → KernelScale Cw) :
    IsJointScaling η S ↔ KPZ.IsJointScaling (toMollifier η) (fun n => toKernelScale (S n)) := by
  simp only [IsJointScaling, KPZ.IsJointScaling, kernelScale_radius_eq]
  rfl

/-- Translation preserves each continuous kernel slice. -/
theorem kernelScale_continuousSlice_eq (S : KernelScale Cw) (st : OrderedTimes) (ω : S.Ω) :
    S.continuousSlice η st ω = (toKernelScale S).continuousSlice (toMollifier η) st ω := rfl

/-- Translation preserves each continuous height slice. -/
theorem stationaryScale_heightSlice_eq (S : StationaryScale η Cw) (t : ℝ)
    (ω : S.toKernelScale.Ω) :
    S.heightSlice t ω = (toStationaryScale S).heightSlice t ω := rfl

/-- Both presentations give the same joint convergence in law. -/
theorem strongLimitAlong_iff {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → Landscape × LimitHeight)
    (S : ℕ → StationaryScale η Cw) :
    StrongLimitAlong P Z S ↔ KPZ.StrongLimitAlong P Z (fun n => toStationaryScale (S n)) := by
  simp only [StrongLimitAlong, KPZ.StrongLimitAlong, isJointScaling_iff,
    kernelScale_continuousSlice_eq, stationaryScale_heightSlice_eq]
  rfl

end Scales

/-- A strong limit in units of `R_*` in either presentation is one in the other. -/
theorem isStarStrongLimit_iff (η : Mollifier) (V : ℝ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight) :
    IsStarStrongLimit η V P Z ↔ KPZ.Strong.IsStarStrongLimit (toMollifier η) V P Z := by
  constructor
  · rintro ⟨S, hS, hStar⟩
    exact ⟨fun n => toStationaryScale (S n), (strongLimitAlong_iff P Z S).mp hS, hStar⟩
  · rintro ⟨S, hS, hStar⟩
    refine ⟨fun n => ofStationaryScale (S n), ?_, hStar⟩
    apply (strongLimitAlong_iff P Z _).mpr
    simpa only [toStationaryScale_ofStationaryScale] using hS

end Bridge

open Bridge

/-- **Theorem A**: the growth of the fluctuations. -/
public theorem theoremA : TheoremA.Stmt := by
  intro η V hV
  obtain ⟨δ, C, hδ, hδ', hC, h⟩ := KPZ.Strong.theoremA (toMollifier η) V hV
  exact ⟨δ, C, hδ, hδ', hC, fun Ω _ P _ ξ hξ => h Ω P ξ ((isWhiteNoise_iff ξ P).mp hξ)⟩

/-- **Theorem B**: the measurements at strong coupling. -/
public theorem theoremB : TheoremB.Stmt := by
  intro η V hV
  obtain ⟨C, hC, h⟩ := KPZ.Strong.theoremB (toMollifier η) V hV
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ ξ hξ l Ωl _ Pl _ ξl hξl v R L hv hvV hR hl _ _ hL μ hμ
  exact h Ω P ξ ((isWhiteNoise_iff ξ P).mp hξ) l Ωl Pl ξl ((isRegularWhiteNoise_iff ξl Pl).mp hξl)
    v R L hv hvV hR hl hL μ ((isStationaryLaw_iff η _ v l μ).mp hμ)

/-- **Corollary 1.3**: the coupling at all scales. -/
public theorem allScales : AllScales.Stmt := by
  intro η V hV
  obtain ⟨C, hC, h⟩ := KPZ.Strong.allScales (toMollifier η) V hV
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ ξ hξ l Ωl _ Pl _ ξl hξl v ε R L hv hvV hε hεR hl _ hsmall hlarge μ hμ
  exact h Ω P ξ ((isWhiteNoise_iff ξ P).mp hξ) l Ωl Pl ξl ((isRegularWhiteNoise_iff ξl Pl).mp hξl)
    v ε R L hv hvV hε hεR hl hsmall hlarge μ ((isStationaryLaw_iff η _ v l μ).mp hμ)

/-- **Theorem C**: uniqueness of the stationary height in every strong limit. -/
public theorem theoremC : TheoremC.Stmt := by
  intro η V hV
  obtain ⟨hAttract, hCompact, hInvariant, hLaw⟩ := KPZ.Strong.theoremC (toMollifier η) V hV
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Ω _ P _ Z hZ
    exact hAttract Ω P Z ((isStarStrongLimit_iff η V P Z).mp hZ)
  · intro E hE
    obtain ⟨C, c, hC, hc, hBound⟩ := hCompact E hE
    refine ⟨C, c, hC, hc, ?_⟩
    intro Ω _ P _ Z hZ
    exact hBound Ω P Z ((isStarStrongLimit_iff η V P Z).mp hZ)
  · intro Ω _ P _ Z hZ
    exact hInvariant Ω P Z ((isStarStrongLimit_iff η V P Z).mp hZ)
  · intro Ω Ω' _ _ P P' _ _ Z Z' hZ hZ'
    exact hLaw Ω Ω' P P' Z Z' ((isStarStrongLimit_iff η V P Z).mp hZ)
      ((isStarStrongLimit_iff η V P' Z').mp hZ')

/-- **Corollary 5.22**: the velocity is negative. -/
public theorem negativeVelocity : NegativeVelocity.Stmt := by
  intro η V hV
  obtain ⟨C, c, hC, hc, h⟩ := KPZ.Strong.negativeVelocity (toMollifier η) V hV
  exact ⟨C, c, hC, hc, fun Ω _ P _ ξ hξ => h Ω P ξ ((isWhiteNoise_iff ξ P).mp hξ)⟩

/-- **Corollary 7.3**: all ends at once, on the plane. -/
public theorem boxPlane : BoxPlane.Stmt := by
  intro η V hV α p hα hp
  obtain ⟨C, hC, h⟩ := KPZ.Strong.boxPlane (toMollifier η) V hV α p hα hp
  exact ⟨C, hC, fun Ω _ P _ ξ hξ => h Ω P ξ ((isWhiteNoise_iff ξ P).mp hξ)⟩

end KPZChallenges.Strong
