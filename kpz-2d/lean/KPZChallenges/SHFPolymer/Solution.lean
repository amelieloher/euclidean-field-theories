module

public import KPZChallenges.SHFPolymer.SolutionBasic
import KPZ.Frozen.SHF.TheoremELimit
import KPZ.Frozen.SHF.TheoremE
import KPZ.Frozen.SHF.TheoremF

/-!
# Theorems E and F of the stochastic heat flow paper

The two presentations use the same functions, measures and limits. The translations below
identify their mollifiers, noise sequences and prelimit scales, and transport the white noise,
stationarity, random-flow, limit-point and strong-limit conditions. This gives the three statements
from the corresponding theorems of the KPZ library.
-/

namespace KPZChallenges.SHFPolymer

open MeasureTheory Filter
open scoped ENNReal NNReal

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

/-- Stationarity of a law under the height flow is the same condition. -/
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

section Flows

/-- Both definitions of a random flow impose the same two conditions. -/
theorem isRandomFlow_iff {Ω : Type*} [MeasurableSpace Ω] (Z : Flow Ω) :
    IsRandomFlow Z ↔ KPZ.SHF.IsRandomFlow Z := by
  constructor <;> rintro ⟨hm, hl⟩ <;> exact ⟨hm, hl⟩

/-- The library noise sequence on the same spaces. -/
def toNoiseSequence (N : NoiseSequence) : KPZ.SHF.NoiseSequence :=
  ⟨N.Ω, N.m, N.P, N.prob, N.ξ, fun k => (isRegularWhiteNoise_iff (N.ξ k) (N.P k)).mp (N.white k)⟩

/-- The challenge noise sequence on the same spaces. -/
def ofNoiseSequence (N : KPZ.SHF.NoiseSequence) : NoiseSequence :=
  ⟨N.Ω, N.m, N.P, N.prob, N.ξ, fun k => (isRegularWhiteNoise_iff (N.ξ k) (N.P k)).mpr (N.white k)⟩

variable (η : Mollifier) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- The kernels converge to the same limits along the same parameters. -/
theorem isLimitAlong_iff (ε v : ℕ → ℝ) (Z : Flow Ω) :
    IsLimitAlong η ε v P Z ↔ KPZ.SHF.IsLimitAlong (toMollifier η) ε v P Z := by
  constructor
  · rintro ⟨N, h⟩
    exact ⟨toNoiseSequence N, h⟩
  · rintro ⟨N, h⟩
    exact ⟨ofNoiseSequence N, h⟩

/-- The limit points in units of `R_*` are the same. -/
theorem isRefLimitPoint_iff (Z : Flow Ω) :
    IsRefLimitPoint η P Z ↔ KPZ.SHF.IsRefLimitPoint (toMollifier η) P Z := by
  simp only [IsRefLimitPoint, KPZ.SHF.IsRefLimitPoint, IsRefLimitAlong, KPZ.SHF.IsRefLimitAlong,
    isRandomFlow_iff, isLimitAlong_iff]
  rfl

/-- The limit points of parameter `θ` are the same. -/
theorem isLimitPoint_iff (θ : ℝ) (Z : Flow Ω) :
    IsLimitPoint η θ P Z ↔ KPZ.SHF.IsLimitPoint (toMollifier η) θ P Z := by
  simp only [IsLimitPoint, KPZ.SHF.IsLimitPoint, isRefLimitPoint_iff]
  rfl

end Flows


/-- The two-sided window imposes the same bounds on the cutoff and strength. -/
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

/-- Translating a kernel scale to the library and back recovers it. -/
theorem ofKernelScale_toKernelScale (S : KernelScale Cw) :
    ofKernelScale (toKernelScale S) = S := rfl

/-- Translating a library kernel scale to the challenge and back recovers it. -/
theorem toKernelScale_ofKernelScale (S : KPZ.KernelScale Cw) :
    toKernelScale (ofKernelScale S) = S := rfl

/-- Translating a stationary scale to the library and back recovers it. -/
theorem ofStationaryScale_toStationaryScale (S : StationaryScale η Cw) :
    ofStationaryScale (toStationaryScale S) = S := rfl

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

/-- Strong limits are the same in both presentations. -/
theorem isStrongLimit_iff (η : Mollifier) (Cw : ℝ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → Landscape × LimitHeight) :
    IsStrongLimit η Cw P Z ↔ KPZ.IsStrongLimit (toMollifier η) Cw P Z := by
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨fun n => toStationaryScale (S n), (strongLimitAlong_iff P Z S).mp hS⟩
  · rintro ⟨S, hS⟩
    refine ⟨fun n => ofStationaryScale (S n), (strongLimitAlong_iff P Z _).mpr ?_⟩
    simpa only [toStationaryScale_ofStationaryScale] using hS

end Scales

/-- Theorem E(a) from the library's statement. -/
theorem theoremE_partLimit_of (h : KPZ.SHF.TheoremE.partLimit.Stmt) : TheoremE.partLimit.Stmt :=
  fun η v hv hv₀ N Ω _ P _ Z₀ hZ hconv T hT hT₂ Pol hPol =>
    h (toMollifier η) v hv hv₀ (toNoiseSequence N) Ω P Z₀ ((isRefLimitPoint_iff η P Z₀).mp hZ)
      hconv T hT hT₂ Pol hPol

/-- Theorem E(b)-(d) from the library's statement. -/
theorem theoremE_of (h : KPZ.SHF.TheoremE.Stmt) : TheoremE.Stmt := by
  intro η
  obtain ⟨C, c, T₀, hC, hc, h⟩ := h (toMollifier η)
  exact ⟨C, c, T₀, hC, hc, fun θ Ω _ P _ Z hZ => h θ Ω P Z ((isLimitPoint_iff η P θ Z).mp hZ)⟩

/-- Theorem F from the library's statement. -/
theorem theoremF_of (h : KPZ.SHF.TheoremF.Stmt) : TheoremF.Stmt := by
  intro η Ω _ P _ Z₀ hZ T hT
  obtain ⟨φ, hφ, Ω', _, P', _, W, hW, h1, h2⟩ :=
    h (toMollifier η) Ω P Z₀ ((isRefLimitPoint_iff η P Z₀).mp hZ) T hT
  exact ⟨φ, hφ, Ω', _, P', _, W, (isStrongLimit_iff η 1 P' W).mpr hW, h1, h2⟩

end Bridge

open Bridge

/-- **Theorem E(a)**: the polymers of the mollified equation converge. -/
public theorem theoremE_partLimit : TheoremE.partLimit.Stmt :=
  theoremE_partLimit_of KPZ.SHF.theoremE_partLimit

/-- **Theorem E(b)-(d)**: localisation and exit of the polymer. -/
public theorem theoremE : TheoremE.Stmt := theoremE_of KPZ.SHF.theoremE

/-- **Theorem F**: limits of the flow at large times are strong limits. -/
public theorem theoremF : TheoremF.Stmt := theoremF_of KPZ.SHF.theoremF

end KPZChallenges.SHFPolymer
