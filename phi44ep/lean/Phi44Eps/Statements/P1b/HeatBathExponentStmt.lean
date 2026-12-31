module

public import Phi44Eps.Defs.P1b.DynamicExponentDefs

/-!
# Theorem A.1: the exponents of the heat-bath dynamics (`t.heatbath`, paper lines 9355–9361)
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace Phi44Eps

/-- **Theorem A.1** (`t.heatbath`, line 9355, "The exponents of the heat-bath dynamics").

Paper: "Let `g = ∞` and `0 < ε < ε_*`. For all large `L` the half-time `τ^H_L` of the critical dynamics exists and is unique. With the function
`γ` of Theorem G, `lim_{κ↓0} log a^H(κ)/log L^H(κ) = γ(ε)` and `lim_{L→∞} log τ^H_L/log L = α + γ(ε)`."

Form of the statement.
* `L^H(κ)^α = Γ^H_κ[v₀]` and `a^H(κ) = 1/(κ L^H(κ)^α)` (line 9351) for the critical dynamics, where `Γ^H_κ[v]` is the critical limit of the
  responses (e.heatbath.form) on tori, for `v = v₀` and `v = v_L` (line 9353). That these limits exist is part of the statement (rule J), and so
  are the positivity of `Γ^H_κ[v₀]` and `L^H(κ) → ∞`, which make the first quotient meaningful.
* For `v = v_L` the series `X_v = ∑ₓ v(x)φ(x)` converges absolutely almost surely under the critical law, and `X_v²` is integrable (rule J, for `𝔼[X_v²]` in the half-time).
* The half-time is quantified over: it exists and is unique for `L ≥ L₀`, where `L₀` may depend on `ε` and `ψ`, and the second limit holds for
  every function `τ` that gives the half-time for all large `L`.
* `γ(ε)` is `mobilityExponent ε`, the object of Theorems G and H, which belongs to the Langevin dynamics at finite `g`. -/
def HeatBathExponents.Stmt : Prop :=
  ∃ ε₁ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 ε₁,
    CriticalObjectsWellDefined ε ⊤ ∧ MobilityExponentWellDefined ε ∧
    (∀ κ : ℝ, 0 < κ →
      Tendsto (fun p : ℝ × ℕ+ => torusHeatBathResponse ε p.1 p.2 κ (zeroWave p.2)) (criticalLimit ε ⊤)
        (𝓝 (criticalHeatBathZero ε κ)) ∧ 0 < criticalHeatBathZero ε κ) ∧
    Tendsto (responseLength ε (criticalHeatBathZero ε)) (𝓝[>] 0) atTop ∧
    Tendsto (fun κ => Real.log (responseInvMobility (criticalHeatBathZero ε) κ) /
      Real.log (responseLength ε (criticalHeatBathZero ε) κ)) (𝓝[>] 0) (𝓝 (mobilityExponent ε)) ∧
    ∀ ψ : PacketProfile,
      (∀ L : ℝ, 1 ≤ L → Summable (fun x => |packetWave ψ L x|) ∧
        (∀ᵐ φ ∂criticalLaw ε ⊤, Summable fun x => |packetWave ψ L x * φ x|) ∧ Integrable (fun φ => fieldPairing (packetWave ψ L) φ ^ 2) (criticalLaw ε ⊤) ∧ ∀ κ : ℝ, 0 < κ →
        Tendsto (fun p : ℝ × ℕ+ => torusHeatBathResponse ε p.1 p.2 κ (periodize p.2 (packetWave ψ L))) (criticalLimit ε ⊤)
          (𝓝 (criticalHeatBathPacket ε (packetWave ψ L) κ))) ∧
      (∃ L₀ : ℝ, ∀ L ≥ L₀, ∃! τ : ℝ, IsHeatBathHalfTime ε (packetWave ψ L) τ) ∧
      ∀ τ : ℝ → ℝ, (∀ᶠ L in atTop, IsHeatBathHalfTime ε (packetWave ψ L) (τ L)) →
        Tendsto (fun L => Real.log (τ L) / Real.log L) atTop (𝓝 (alphaExp ε + mobilityExponent ε))

end Phi44Eps
