module

public import KPZChallenges.SHFFluct.SolutionBasic
import KPZ.Frozen.SHF.TheoremC
import KPZ.Frozen.SHF.TheoremCSizeFunction
import KPZ.Frozen.SHF.TheoremD
import KPZ.Frozen.SHF.TheoremDExchange
import KPZ.Frozen.SHF.TheoremDExchangeTsai
import KPZ.Frozen.SHF.TheoremDMollifier

/-!
# Theorems C and D of the stochastic heat flow paper

The two presentations use the same functions, measures and limits. The translations below
identify their mollifiers and noise sequences, and transport the white noise, random-flow,
limit-point and Tsai conditions. This gives the six statements from the corresponding theorems of
the KPZ library.
-/

namespace KPZChallenges.SHFFluct

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace Bridge

/-- The library mollifier with the same function and properties. -/
def toMollifier (η : Mollifier) : KPZ.Mollifier :=
  ⟨η.toFun, η.contDiff, η.radial, η.nonneg, η.integral_eq_one, η.support_subset⟩

/-- The challenge mollifier with the same function and properties. -/
def ofMollifier (η : KPZ.Mollifier) : Mollifier :=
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

/-- Tsai's facts say the same in both presentations. -/
theorem tsaiFacts_iff (θ : ℝ) : TsaiFacts θ ↔ KPZ.SHF.TsaiFacts θ := by
  constructor
  · intro h η₁ η₂ Ω₁ Ω₂ _ _ P₁ P₂ _ _ Z₁ Z₂ h₁ h₂
    exact h (ofMollifier η₁) (ofMollifier η₂) Ω₁ Ω₂ P₁ P₂ Z₁ Z₂
      ((isLimitPoint_iff (ofMollifier η₁) P₁ θ Z₁).mpr h₁)
      ((isLimitPoint_iff (ofMollifier η₂) P₂ θ Z₂).mpr h₂)
  · intro h η₁ η₂ Ω₁ Ω₂ _ _ P₁ P₂ _ _ Z₁ Z₂ h₁ h₂
    exact h (toMollifier η₁) (toMollifier η₂) Ω₁ Ω₂ P₁ P₂ Z₁ Z₂
      ((isLimitPoint_iff η₁ P₁ θ Z₁).mp h₁) ((isLimitPoint_iff η₂ P₂ θ Z₂).mp h₂)

/-- Theorem C from the library's Theorem C. -/
theorem theoremC_of (h : KPZ.SHF.TheoremC.Stmt) : TheoremC.Stmt := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h⟩ := h
  refine ⟨C₁, c₁, hC₁, hc₁, fun η => ?_⟩
  obtain ⟨δ, C, c, hδ, hδ', hC, hc, Cp, Cpα, hCp, hCpα, ha, hd, he, hm⟩ := h (toMollifier η)
  refine ⟨δ, C, c, hδ, hδ', hC, hc, Cp, Cpα, hCp, hCpα, ?_, ?_, ?_, ?_⟩
  · intro Ω _ P _ Z₀ hZ
    exact ha Ω P Z₀ ((isRefLimitPoint_iff η P Z₀).mp hZ)
  · intro b hb hb'
    obtain ⟨θ₀, Cb, hCb, Cpb, hCpb, h'⟩ := hd b hb hb'
    exact ⟨θ₀, Cb, hCb, Cpb, hCpb, fun θ Ω _ P _ Z hZ =>
      h' θ Ω P Z ((isLimitPoint_iff η P θ Z).mp hZ)⟩
  · intro d hd'
    obtain ⟨θ₀, Cd, hCd, Cpd, hCpd, h'⟩ := he d hd'
    exact ⟨θ₀, Cd, hCd, Cpd, hCpd, fun θ Ω _ P _ Z hZ =>
      h' θ Ω P Z ((isLimitPoint_iff η P θ Z).mp hZ)⟩
  · intro θ Ω _ P _ Z hZ
    exact hm θ Ω P Z ((isLimitPoint_iff η P θ Z).mp hZ)

/-- Theorem C(a), second sentence, from the library's statement. -/
theorem tsai_sizeFunction_of (h : KPZ.SHF.Tsai.sizeFunction.Stmt) : Tsai.sizeFunction.Stmt :=
  fun η θ hT Ω₁ Ω₂ _ _ P₁ P₂ _ _ Z₁ Z₂ h₁ h₂ =>
    h (toMollifier η) θ ((tsaiFacts_iff θ).mp hT) Ω₁ Ω₂ P₁ P₂ Z₁ Z₂
      ((isLimitPoint_iff η P₁ θ Z₁).mp h₁) ((isLimitPoint_iff η P₂ θ Z₂).mp h₂)

/-- Theorem D from the library's Theorem D. -/
theorem theoremD_of (h : KPZ.SHF.TheoremD.Stmt) : TheoremD.Stmt := by
  intro η
  obtain ⟨C, T₀, hC, Cp, hCp, h⟩ := h (toMollifier η)
  exact ⟨C, T₀, hC, Cp, hCp, fun Ω _ P _ Z₀ hZ => h Ω P Z₀ ((isRefLimitPoint_iff η P Z₀).mp hZ)⟩

/-- (1.15) along a sequence from the library's statement. -/
theorem theoremD_partExchange_of (h : KPZ.SHF.TheoremD.partExchange.Stmt) :
    TheoremD.partExchange.Stmt :=
  fun η v hv hv₀ N Ω _ P _ Z₀ hZ hconv =>
    h (toMollifier η) v hv hv₀ (toNoiseSequence N) Ω P Z₀ ((isRefLimitPoint_iff η P Z₀).mp hZ)
      hconv

/-- (1.15) from Tsai's facts, from the library's statement. -/
theorem tsai_exchange_of (h : KPZ.SHF.Tsai.exchange.Stmt) : Tsai.exchange.Stmt := by
  intro η hT Ω₀ _ P₀ _ Z₀ hZ
  obtain ⟨eT, heT, h⟩ := h (toMollifier η) ((tsaiFacts_iff _).mp hT) Ω₀ P₀ Z₀
    ((isRefLimitPoint_iff η P₀ Z₀).mp hZ)
  refine ⟨eT, heT, fun T hT₂ e he => ?_⟩
  obtain ⟨v₀, hv₀, h'⟩ := h T hT₂ e he
  exact ⟨v₀, hv₀, fun v hv hvv Ω _ P _ ξ hξ =>
    h' v hv hvv Ω P ξ ((isRegularWhiteNoise_iff ξ P).mp hξ)⟩

/-- The independence of the mollifier from the library's statement. -/
theorem tsai_mollifierIndependence_of (h : KPZ.SHF.Tsai.mollifierIndependence.Stmt) :
    Tsai.mollifierIndependence.Stmt :=
  fun θ hT η₁ η₂ Ω₁ Ω₂ _ _ P₁ P₂ _ _ Z₁ Z₂ h₁ h₂ =>
    h θ ((tsaiFacts_iff θ).mp hT) (toMollifier η₁) (toMollifier η₂) Ω₁ Ω₂ P₁ P₂ Z₁ Z₂
      ((isRefLimitPoint_iff η₁ P₁ Z₁).mp h₁) ((isRefLimitPoint_iff η₂ P₂ Z₂).mp h₂)

end Bridge

open Bridge

/-- **Theorem C**: the fluctuations of the flow. -/
public theorem theoremC : TheoremC.Stmt := theoremC_of KPZ.SHF.theoremC

/-- **Theorem C(a), second sentence**, from Tsai's facts. -/
public theorem tsai_sizeFunction : Tsai.sizeFunction.Stmt :=
  tsai_sizeFunction_of KPZ.SHF.tsai_sizeFunction

/-- **Theorem D**: the free energy of the flow. -/
public theorem theoremD : TheoremD.Stmt := theoremD_of KPZ.SHF.theoremD

/-- **Theorem D, (1.15) along a sequence.** -/
public theorem theoremD_partExchange : TheoremD.partExchange.Stmt :=
  theoremD_partExchange_of KPZ.SHF.theoremD_partExchange

/-- **Theorem D, (1.15)**, from Tsai's facts. -/
public theorem tsai_exchange : Tsai.exchange.Stmt := tsai_exchange_of KPZ.SHF.tsai_exchange

/-- **Theorem D, independence of the mollifier**, from Tsai's facts. -/
public theorem tsai_mollifierIndependence : Tsai.mollifierIndependence.Stmt :=
  tsai_mollifierIndependence_of KPZ.SHF.tsai_mollifierIndependence

end KPZChallenges.SHFFluct
