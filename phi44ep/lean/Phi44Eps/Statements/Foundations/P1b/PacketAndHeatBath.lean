module

public import Phi44Eps.Defs.P1b.DynamicExponentDefs
public import Phi44Eps.Statements.Foundations.FndA.Torus

/-!
# Background for the wave packets and the heat-bath dynamics (paper, lines 5935, 9344, 9383)

* `PacketWaveNorms.Stmt`, `PacketWaveFourier.Stmt`: the facts of line 5935 on `v_L`.
* `CriticalIsingPairing.Stmt`: the observables `X_v` of the critical Ising field.
* `HeatBathResolvent.Stmt`: the response (e.heatbath.form) is that of the dynamics in which every spin is replaced at rate one by a sample from its
  conditional law.
-/

@[expose] public section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace Phi44Eps

/-- Background (line 5935): "Constants may depend on the profile `ψ`, which is fixed. We have `|v_L| = 1` and `‖v_L‖_{ℓ¹} ≤ C L^{3/2}`." The function `v_L`
is even. -/
def PacketWaveNorms.Stmt : Prop :=
  ∀ ψ : PacketProfile, ∃ C > (0 : ℝ), ∀ L : ℝ, 1 ≤ L →
    Summable (fun x => |packetWave ψ L x|) ∧ ∑' x, |packetWave ψ L x| ≤ C * L ^ (3 / 2 : ℝ) ∧
    ∑' x, packetWave ψ L x ^ 2 = 1 ∧ ∀ x, packetWave ψ L (-x) = packetWave ψ L x

/-- **The Fourier transform of `v_L`** (background; lines 377 and 5935: "on `𝕋_n` the Fourier transform of `v_L` is supported in `{|p| ≤ 1.1/L}`"; used in lines 5953–5957). On `ℤ³` it is `L^{3/2}ψ(Lp)` for
`p ∈ [-π,π]³`, and on every torus the periodisation of `v_L` has the same transform at the momenta `p = 2πk/N` in `[-π,π]³`. Route: `p ↦ L^{3/2}ψ(Lp)` extends to a smooth periodic function, since
`1.1/L < π`; its Fourier series converges absolutely, and `v_L` is the family of its coefficients. -/
def PacketWaveFourier.Stmt : Prop :=
  ∀ (ψ : PacketProfile) (L : ℝ), 1 ≤ L →
    Summable (fun x => |packetWave ψ L x|) ∧
    (∀ p ∈ brillouinZone, latticeFourier (packetWave ψ L) p = ((L ^ (3 / 2 : ℝ) * ψ.toFun (L • p) : ℝ) : ℂ)) ∧
    ∀ (N : ℕ) [NeZero N] (k : TorusSite N),
      torusFourier (periodize N (packetWave ψ L)) k = ((L ^ (3 / 2 : ℝ) * ψ.toFun (L • ((2 * Real.pi / (N : ℝ)) • siteToSpace (torusRep k))) : ℝ) : ℂ)

/-- **The observables of the critical Ising field** (background; lines 377, 5935, 9351). For `v ∈ ℓ¹(ℤ³)` the series `X_v = ∑ₓ v(x)φ(x)` converges absolutely almost surely, and `X_v²` is integrable. Route:
`φ(x)² = b` in every box, so `𝔼[(φ(x)²-b)²] = 0` in the limit, and `|φ(x)| = √b` for all `x` almost surely. -/
def CriticalIsingPairing.Stmt : Prop :=
  ∀ ε : ℝ, CriticalObjectsWellDefined ε ⊤ → ∀ v : Field, Summable (fun x => |v x|) →
    (∀ᵐ φ ∂criticalLaw ε ⊤, Summable fun x => |v x * φ x|) ∧ Integrable (fun φ => fieldPairing v φ ^ 2) (criticalLaw ε ⊤)

/-- Background (lines 9344–9346, 9383): for every law `μ` on `ℝ^X`, `X` finite, `𝓗(F) = −⟨F, 𝓛F⟩` for the generator `𝓛` of the heat-bath dynamics, and
`Γ^H_κ = ∫₀^∞ κe^{-κt} ⟨f, (1 − P_t)f⟩ dt` for its semigroup `P_t = e^{t𝓛}`, with a convergent
integral. The minimum in (e.heatbath.form) is attained, at the solution `F` of `F - κ⁻¹𝓛F = f`. -/
def HeatBathResolvent.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (μ : Measure (X → ℝ)) [IsProbabilityMeasure μ] (f : Lp ℝ 2 μ),
    heatBathForm μ f = -⟪f, heatBathGenerator μ f⟫_ℝ ∧
    ∀ κ : ℝ, 0 < κ →
      (∃ F : Lp ℝ 2 μ, F - κ⁻¹ • heatBathGenerator μ F = f ∧ heatBathResponse μ κ f = (∫ φ, (f φ - F φ) ^ 2 ∂μ) + κ⁻¹ * heatBathForm μ F) ∧
      IntegrableOn (fun t => κ * Real.exp (-κ * t) * ⟪f, f - heatBathSemigroup μ t f⟫_ℝ) (Set.Ioi (0 : ℝ)) ∧
      heatBathResponse μ κ f = ∫ t in Set.Ioi (0 : ℝ), κ * Real.exp (-κ * t) * ⟪f, f - heatBathSemigroup μ t f⟫_ℝ

end Phi44Eps
