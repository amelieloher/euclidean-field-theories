module

public import Phi44Eps.Defs.P1b.DynamicExponentDefs

/-!
# Theorem G: the dynamic exponent (`t.z`, paper lines 384–393)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Phi44Eps

/-- **Theorem G** (`t.z`, line 384, "The dynamic exponent").

Paper: "There is a function `γ : (0,ε_*) → [0,∞)` such that, for every `0 < ε < ε_*` and every `0 < g < ∞`,
`lim_{κ↓0} log a(κ)/log L(κ) = γ(ε)` and `lim_{L→∞} log τ_L/log L = α + γ(ε)`." Line 382: "There is exactly one such number [`τ_L`] for every
`L ≥ 1` (Lemma `l.vol.packet`)."

Form of the statement.
* `γ` is the function `mobilityExponent` of `ε` alone (see `Phi44Eps.Defs.P1b.DynamicExponentDefs`): the same object in Theorems G, H and
  A.1. It is chosen before `g`, the noise, the solution, and the profile `ψ`. `MobilityExponentWellDefined ε` contains `γ(ε) ≥ 0`.
* The limits hold for every solution of the critical dynamics on every probability space (all of them have one law by Theorem F), and
  a critical dynamics exists, so the statement is not vacuous.
* `HasMobility φ P κ` for every `κ > 0` says that `a(κ)` and `L(κ)` are the paper's numbers (Theorem F), and `L(κ) → ∞` (Lemma
  `l.vol.rate`) that the first quotient is meaningful for small `κ` (rule J).
* The half-time is quantified over: for every profile `ψ` and every `L ≥ 1` there is exactly one half-time of `v_L`, and the second limit
  holds for the function `τ` of half-times (values at `L < 1` do not matter). -/
def DynamicExponentExists.Stmt : Prop :=
  ∃ ε₁ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 ε₁,
    MobilityExponentWellDefined ε ∧
    ∀ g : ℝ≥0∞, 0 < g → g < ⊤ →
      CriticalObjectsWellDefined ε g ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : Site → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → Field),
        IsProbabilityMeasure P ∧ IsCriticalDynamics ε g W φ P) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : Site → ℝ≥0 → Ω → ℝ)
        (φ : ℝ≥0 → Ω → Field), IsCriticalDynamics ε g W φ P →
        (∀ κ : ℝ, 0 < κ → HasMobility φ P κ) ∧
        Tendsto (relaxLength ε φ P) (𝓝[>] 0) atTop ∧
        Tendsto (fun κ => Real.log (invMobility φ P κ) / Real.log (relaxLength ε φ P κ)) (𝓝[>] 0) (𝓝 (mobilityExponent ε)) ∧
        ∀ ψ : PacketProfile,
          (∀ L : ℝ, 1 ≤ L → HasPacketCorr φ P (packetWave ψ L) ∧ ∃! τ : ℝ, IsHalfTime φ P (packetWave ψ L) τ) ∧
          ∀ τ : ℝ → ℝ, (∀ L : ℝ, 1 ≤ L → IsHalfTime φ P (packetWave ψ L) (τ L)) →
            Tendsto (fun L => Real.log (τ L) / Real.log L) atTop (𝓝 (alphaExp ε + mobilityExponent ε))

end Phi44Eps
