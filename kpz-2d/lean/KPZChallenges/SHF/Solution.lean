module

public import KPZChallenges.SHF.SolutionBasic
import KPZ.Frozen.SHF.TheoremA
import KPZ.Frozen.SHF.TheoremARegularity
import KPZ.Frozen.SHF.TheoremB

/-!
# Theorems A and B of the stochastic heat flow paper

The two presentations use the same functions, measures and limits. The translations below
identify their mollifiers, noise sequences and prelimit data, and transport the white noise,
stationarity, random-flow, limit-point and two-future conditions. This gives the three statements
from the corresponding theorems of the KPZ library.
-/

namespace KPZChallenges.SHF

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

/-- The library torus noise sequence on the same spaces. -/
def toTorusNoiseSequence {side : ℕ → ℝ≥0∞} (N : TorusNoiseSequence side) :
    KPZ.SHF.TorusNoiseSequence side :=
  ⟨N.Ω, N.m, N.P, N.prob, N.ξ, fun k => (isRegularWhiteNoise_iff (N.ξ k) (N.P k)).mp (N.white k)⟩

/-- The challenge torus noise sequence on the same spaces. -/
def ofTorusNoiseSequence {side : ℕ → ℝ≥0∞} (N : KPZ.SHF.TorusNoiseSequence side) :
    TorusNoiseSequence side :=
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

section Stationary

variable {η : Mollifier} {R : ℝ}

/-- The library data of Theorem A on the same spaces. -/
def toStationarySequence (S : StationarySequence η R) :
    KPZ.SHF.StationarySequence (toMollifier η) R where
  eps := S.eps
  v := S.v
  side := S.side
  eps_pos := S.eps_pos
  v_pos := S.v_pos
  tendsto_eps := S.tendsto_eps
  tendsto_side := S.tendsto_side
  length_eq := S.length_eq
  Ω := S.Ω
  m := S.m
  P := S.P
  prob := S.prob
  ξ := S.ξ
  white := fun k => (isRegularWhiteNoise_iff (S.ξ k) (S.P k)).mp (S.white k)
  H := S.H
  stationary := fun k =>
    (isStationarySolution_iff η (S.eps k) (S.v k) (S.ξ k) (S.P k) (S.H k)).mp (S.stationary k)

/-- The library data of Corollary 4.2 on the same spaces. -/
def toTwoFutureSequence (S : TwoFutureSequence η R) :
    KPZ.SHF.TwoFutureSequence (toMollifier η) R where
  toStationarySequence := toStationarySequence S.toStationarySequence
  ξ' := S.ξ'
  white' := fun k => (isRegularWhiteNoise_iff (S.ξ' k) (S.P k)).mp (S.white' k)
  indep' := S.indep'

/-- Evolution maps are the same. -/
theorem isEvolutionMap_iff (Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane) :
    IsEvolutionMap Ψ ↔ KPZ.SHF.IsEvolutionMap Ψ := by
  constructor <;> rintro ⟨hm, hl⟩ <;> exact ⟨hm, hl⟩

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Two futures are the same. -/
theorem isTwoFutures_iff (ν₀ : Ω → Measure Plane) (Z : Flow Ω)
    (Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane)
    (μ₀ : Ω → Measure Plane) (Z1 Z2 : Flow Ω) (ν1 ν2 : ℝ≥0 → Ω → Measure Plane) :
    IsTwoFutures P ν₀ Z Ψ P μ₀ Z1 Z2 ν1 ν2 ↔ KPZ.SHF.IsTwoFutures P ν₀ Z Ψ P μ₀ Z1 Z2 ν1 ν2 := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨h1, h2, h3, (isRandomFlow_iff Z1).mp h4, (isRandomFlow_iff Z2).mp h5, h6, h7, h8,
      h9, h10⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨h1, h2, h3, (isRandomFlow_iff Z1).mpr h4, (isRandomFlow_iff Z2).mpr h5, h6, h7, h8,
      h9, h10⟩

/-- The joint convergence along a subsequence is the same. -/
theorem isStationaryLimitAlong_iff (θ : ℝ) (S : StationarySequence η (unitLength η θ))
    (φ : ℕ → ℕ) (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω) :
    IsStationaryLimitAlong η θ S φ P ν Z ↔
      KPZ.SHF.IsStationaryLimitAlong (toMollifier η) θ (toStationarySequence S) φ P ν Z := by
  simp only [IsStationaryLimitAlong, KPZ.SHF.IsStationaryLimitAlong, isLimitPoint_iff,
    isLimitAlong_iff]
  rfl

/-- The conclusions of Theorem A are the same. -/
theorem stationaryConclusions_iff (θ : ℝ) (S : StationarySequence η (unitLength η θ))
    (φ : ℕ → ℕ) (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω)
    (Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane) :
    StationaryConclusions η θ S φ P ν Z Ψ ↔
      KPZ.SHF.StationaryConclusions (toMollifier η) θ (toStationarySequence S) φ P ν Z Ψ := by
  simp only [StationaryConclusions, KPZ.SHF.StationaryConclusions, isStationaryLimitAlong_iff,
    isEvolutionMap_iff]
  rfl

/-- The conclusions of Corollary 4.2 are the same. -/
theorem twoFutureConclusions_iff (θ : ℝ) (S : TwoFutureSequence η (unitLength η θ))
    (φ : ℕ → ℕ) (ν1 ν2 : ℝ≥0 → Ω → Measure Plane) (Z1 Z2 : Flow Ω)
    (Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane) :
    TwoFutureConclusions η θ S φ P ν1 ν2 Z1 Z2 Ψ ↔
      KPZ.SHF.TwoFutureConclusions (toMollifier η) θ (toTwoFutureSequence S) φ P ν1 ν2 Z1 Z2
        Ψ := by
  simp only [TwoFutureConclusions, KPZ.SHF.TwoFutureConclusions, stationaryConclusions_iff,
    isTwoFutures_iff]
  rfl

omit [IsProbabilityMeasure P] in
/-- The convergence of the measurements is the same. -/
theorem measurementsConverge_iff {R₀ : ℝ} (S : StationarySequence η R₀) (φ : ℕ → ℕ)
    (ν1 ν2 : ℝ≥0 → Ω → Measure Plane) (R : ℝ) :
    MeasurementsConverge S φ P ν1 ν2 R ↔
      KPZ.SHF.MeasurementsConverge (toStationarySequence S) φ P ν1 ν2 R := by
  constructor
  · intro h μ hμ N
    exact h μ (fun k => (isStationaryLaw_iff η _ _ _ _).mpr (hμ k)) (ofTorusNoiseSequence N)
  · intro h μ hμ N
    exact h μ (fun k => (isStationaryLaw_iff η _ _ _ _).mp (hμ k)) (toTorusNoiseSequence N)

end Stationary

/-- Theorem A from the library's Theorem A. -/
theorem theoremA_of (h : KPZ.SHF.TheoremA.Stmt) : TheoremA.Stmt := by
  intro η θ S
  obtain ⟨hT, h⟩ := h (toMollifier η) θ (toStationarySequence S)
  refine ⟨hT, fun φ hφ => ?_⟩
  obtain ⟨ψ, hψ, Ω, _, P, _, ν, Z, Ψ, hc⟩ := h φ hφ
  exact ⟨ψ, hψ, Ω, _, P, _, ν, Z, Ψ, (stationaryConclusions_iff P θ S _ ν Z Ψ).mpr hc⟩

/-- The regularity of Theorem A from the library's. -/
theorem stationary_partRegularity_of (h : KPZ.SHF.Stationary.partRegularity.Stmt) :
    Stationary.partRegularity.Stmt := by
  intro η θ
  obtain ⟨h1, h2, h3⟩ := h (toMollifier η) θ
  refine ⟨fun S φ hφ Ω _ P _ ν Z Ψ hc =>
    h1 (toStationarySequence S) φ hφ Ω P ν Z Ψ ((stationaryConclusions_iff P θ S φ ν Z Ψ).mp hc),
    fun B p hB hp => ?_, fun p hp => ?_⟩
  · obtain ⟨C, hC⟩ := h2 B p hB hp
    exact ⟨C, fun S φ hφ Ω _ P _ ν Z Ψ hc =>
      hC (toStationarySequence S) φ hφ Ω P ν Z Ψ ((stationaryConclusions_iff P θ S φ ν Z Ψ).mp hc)⟩
  · obtain ⟨C, hC⟩ := h3 p hp
    exact ⟨C, fun S φ hφ Ω _ P _ ν Z Ψ hc =>
      hC (toStationarySequence S) φ hφ Ω P ν Z Ψ ((stationaryConclusions_iff P θ S φ ν Z Ψ).mp hc)⟩

/-- Theorem B from the library's Theorem B. -/
theorem theoremB_of (h : KPZ.SHF.TheoremB.Stmt) : TheoremB.Stmt := by
  intro η
  obtain ⟨uStar, c₀, c₁, C, hu, hC, h⟩ := h (toMollifier η)
  refine ⟨uStar, c₀, c₁, C, hu, hC, ?_⟩
  intro θ S φ hφ Ω _ P _ ν1 ν2 Z1 Z2 Ψ hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := h θ (toTwoFutureSequence S) φ hφ Ω P ν1 ν2 Z1 Z2 Ψ
    ((twoFutureConclusions_iff P θ S φ ν1 ν2 Z1 Z2 Ψ).mp hc)
  refine ⟨fun R hR => ?_, h2, h3, h4, h5⟩
  obtain ⟨a, b, c, d, e, f⟩ := h1 R hR
  exact ⟨a, b, c, d, e, (measurementsConverge_iff P S.toStationarySequence φ ν1 ν2 R).mpr f⟩

end Bridge

open Bridge

/-- **Theorem A**: a stationary measure of the flow. -/
public theorem theoremA : TheoremA.Stmt := theoremA_of KPZ.SHF.theoremA

/-- **Theorem A, last sentence**: the regularity of the stationary measures. -/
public theorem stationary_partRegularity : Stationary.partRegularity.Stmt :=
  stationary_partRegularity_of KPZ.SHF.stationary_partRegularity

/-- **Theorem B**: weak and strong coupling on the stationary measure. -/
public theorem theoremB : TheoremB.Stmt := theoremB_of KPZ.SHF.theoremB

end KPZChallenges.SHF
