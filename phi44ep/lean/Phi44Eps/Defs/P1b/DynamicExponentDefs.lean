module

public import Phi44Eps.Defs.P1b.CriticalDynamicsDefs
public import Phi44Eps.Defs.P1b.WavePacket
public import Phi44Eps.Defs.P1b.FiniteDiffusion
public import Phi44Eps.Defs.P1b.HeatBath
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The exponent `γ(ε)`, the number `γ₂`, and the critical heat-bath dynamics (paper, lines 384–412, 5804–5809, 9338–9352)

**Lengths and mobilities from a response.** On a torus the paper defines the length and the inverse mobility of every dynamics by the
response `Γ_κ[v₀]` of the zero wave: `L(κ)^α = Γ_κ[v₀]` and `a(κ) = 1/(κ L(κ)^α)` (lines 5804–5809; the same for the observation, e.obs.wave,
and for the heat-bath dynamics, line 9351). `responseLength` and `responseInvMobility` are these formulas for a function `κ ↦ Γ_κ[v₀]`.

**The exponent.** `mobilityExponent ε = γ(ε)` is ONE object, shared by Theorems G, H and A.1. Theorem G introduces `γ` by its property
(e.thm.G). Following rule P it is defined here by a literal limit for the reference coupling `g = 1`:
`γ(ε) = lim_{κ↓0} log a(κ) / log L(κ)`, where `L(κ)^α` is the critical limit of the responses `Γ_κ[v₀]` of the Langevin dynamics on tori,
and `Γ_κ[v₀]` is the minimum of the energy (e.vol.min). No solution of the stochastic equation is chosen. By Lemma `l.vol.response`,
(e.vol.length) and (e.vol.min) these are the numbers `a(κ)`, `L(κ)` of the critical dynamics at `g = 1`.
The choice of this definition does not matter for the meaning of the theorems: Theorem G says that for EVERY coupling and EVERY solution of
the critical dynamics the quotient `log a(κ)/log L(κ)` of e.mobility and e.length tends to `mobilityExponent ε`, and solutions exist; so
the number is determined by Theorem G. `MobilityExponentWellDefined ε` says that the limits in the definition exist (rule J).

**The heat-bath dynamics.** For the critical dynamics on `ℤ³` the paper uses "the limits in Lemma `l.heatbath.facts`(iii)" (line 9353): the
critical limits of `Γ^H_κ[v]` for `v = v₀` and `v = v_L`. These are `criticalHeatBathZero` and `criticalHeatBathPacket`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace Phi44Eps

/-! ### Length and inverse mobility of a response -/

/-- `L(κ) = Γ_κ[v₀]^{1/α}` (e.vol.length, line 5806; e.obs.wave; line 9351) for the response `Γ : κ ↦ Γ_κ[v₀]` of the zero wave. -/
def responseLength (ε : ℝ) (Γ : ℝ → ℝ) (κ : ℝ) : ℝ := Γ κ ^ (1 / alphaExp ε)

/-- `a(κ) = 1/(κ L(κ)^α) = 1/(κ Γ_κ[v₀])` (lines 5804, 9351). -/
def responseInvMobility (Γ : ℝ → ℝ) (κ : ℝ) : ℝ := (κ * Γ κ)⁻¹

/-! ### Waves on the torus -/

/-- The zero wave `v₀ = |𝕋_n|^{-1/2}`, the constant function with norm one (line 5457). -/
def zeroWave (n : ℕ) [NeZero n] : TorusField n := fun _ => ((n : ℝ) ^ 3) ^ (-(1 / 2) : ℝ)

/-- The periodisation of a summable function `v` on `ℤ³`: `z ↦ ∑_{x ≡ z} v(x)` on the torus of side `n` (line 5457). -/
def periodize (n : ℕ) (v : Field) : TorusField n := fun z => ∑' x : {x : Site // torusProj n x = z}, v x

/-! ### The response of the Langevin dynamics, and `γ(ε)` -/

/-- The response `Γ_κ[v]` of the Langevin dynamics of the spins on the torus of side `n` with the mass `lam` (e.vol.min, line 5820). -/
def torusSpinResponse (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (n : ℕ) [NeZero n] (κ : ℝ) (v : TorusField n) : ℝ :=
  diffusionResponse 1 (torusLaw n ε g lam 0 0) κ (fieldPairing v)

/-- The critical limit of the response `Γ_κ[v₀]` of the zero wave on tori, for the Langevin dynamics with a finite coupling `g`; it is
`∑ₓ Γ_κ(x) = L(κ)^α` for the critical dynamics (e.vol.length, line 5806). -/
def criticalZeroResponse (ε : ℝ) (g : ℝ≥0∞) (κ : ℝ) : ℝ :=
  limUnder (criticalLimit ε g) fun p => torusSpinResponse ε g p.1 p.2 κ (zeroWave p.2)

/-- The exponent `γ(ε)` of Theorem G (e.thm.G, line 388): `lim_{κ↓0} log a(κ)/log L(κ)` for the reference coupling `g = 1`. -/
def mobilityExponent (ε : ℝ) : ℝ :=
  limUnder (𝓝[>] 0) fun κ =>
    Real.log (responseInvMobility (criticalZeroResponse ε 1) κ) / Real.log (responseLength ε (criticalZeroResponse ε 1) κ)

/-- The dynamic exponent `z(ε) = α + γ(ε)` (line 395). -/
def dynamicExponent (ε : ℝ) : ℝ := alphaExp ε + mobilityExponent ε

/-- The limits in the definition of `γ(ε)` exist (rule J), and `γ(ε) ≥ 0` (line 386): the critical point of the reference coupling `g = 1` is well defined, the responses of the zero wave converge in the
critical limit at `g = 1` to a positive number, the length tends to infinity as `κ ↓ 0`, and the quotient of the logarithms converges. -/
structure MobilityExponentWellDefined (ε : ℝ) : Prop where
  critical_reference : CriticalObjectsWellDefined ε 1
  tendsto_response : ∀ κ : ℝ, 0 < κ →
    Tendsto (fun p : ℝ × ℕ+ => torusSpinResponse ε 1 p.1 p.2 κ (zeroWave p.2)) (criticalLimit ε 1) (𝓝 (criticalZeroResponse ε 1 κ))
  response_pos : ∀ κ : ℝ, 0 < κ → 0 < criticalZeroResponse ε 1 κ
  tendsto_length : Tendsto (responseLength ε (criticalZeroResponse ε 1)) (𝓝[>] 0) atTop
  tendsto_quotient : Tendsto (fun κ => Real.log (responseInvMobility (criticalZeroResponse ε 1) κ) /
    Real.log (responseLength ε (criticalZeroResponse ε 1) κ)) (𝓝[>] 0) (𝓝 (mobilityExponent ε))
  nonneg : 0 ≤ mobilityExponent ε

/-! ### The number `γ₂` -/

/-- The integrand of (e.gamma2), line 406, with `q₃ = −q₁ − q₂`:
`exp(−|q₁|^{3/2} − |q₂|^{3/2} − |q₃|^{3/2}) / (|q₁|^{3/2} |q₂|^{3/2} |q₃|^{3/2})`. The value where some `q_i` vanishes is `0`, on a null set. -/
def gammaTwoIntegrand (q : Space × Space) : ℝ :=
  Real.exp (-‖q.1‖ ^ (3 / 2 : ℝ) - ‖q.2‖ ^ (3 / 2 : ℝ) - ‖-q.1 - q.2‖ ^ (3 / 2 : ℝ)) /
    (‖q.1‖ ^ (3 / 2 : ℝ) * ‖q.2‖ ^ (3 / 2 : ℝ) * ‖-q.1 - q.2‖ ^ (3 / 2 : ℝ))

/-- The number `γ₂ = (4π⁴/9) ∬ gammaTwoIntegrand dq₁ dq₂/(2π)⁶` (e.gamma2, line 406). -/
def gammaTwo : ℝ :=
  4 * Real.pi ^ 4 / 9 * ((∫ q, gammaTwoIntegrand q) / (2 * Real.pi) ^ 6)

/-! ### The heat-bath dynamics of the critical Ising model -/

/-- The response `Γ^H_κ[v]` of the heat-bath dynamics of the Ising model on the torus of side `n` with `b = −lam` (e.heatbath.form, line
9346). -/
def torusHeatBathResponse (ε lam : ℝ) (n : ℕ) [NeZero n] (κ : ℝ) (v : TorusField n) : ℝ :=
  heatBathResponse (torusLaw n ε ⊤ lam 0 0) κ (fieldPairing v)

/-- `Γ^H_κ[v₀] = L^H(κ)^α` for the critical heat-bath dynamics on `ℤ³`: the critical limit of the responses of the zero wave on tori (lines
9350–9353, Lemma `l.heatbath.facts`(iii)). -/
def criticalHeatBathZero (ε κ : ℝ) : ℝ :=
  limUnder (criticalLimit ε ⊤) fun p => torusHeatBathResponse ε p.1 p.2 κ (zeroWave p.2)

/-- `Γ^H_κ[v]` for the critical heat-bath dynamics on `ℤ³` and a summable `v`, used for `v = v_L`: the critical limit of the responses of
the periodisations of `v` (lines 9351–9353, Lemma `l.heatbath.facts`(iii)). -/
def criticalHeatBathPacket (ε : ℝ) (v : Field) (κ : ℝ) : ℝ :=
  limUnder (criticalLimit ε ⊤) fun p => torusHeatBathResponse ε p.1 p.2 κ (periodize p.2 v)

/-- `𝔼[X_v²]` for the critical Ising field; `V_L` for `v = v_L` (lines 377, 5935). It is a Bochner integral of the square of a series; Theorem A.1 asserts that the series converges absolutely almost surely and that the square is integrable (rule J). -/
def criticalIsingVariance (ε : ℝ) (v : Field) : ℝ := ∫ φ, fieldPairing v φ ^ 2 ∂criticalLaw ε ⊤

/-- `τ` is a half-time `τ^H_L` of the wave `v = v_L` for the critical heat-bath dynamics (line 9351): `0 < τ < ∞` and
`Γ^H_{1/τ}[v] = ½ 𝔼[X_v²]`. -/
def IsHeatBathHalfTime (ε : ℝ) (v : Field) (τ : ℝ) : Prop :=
  0 < τ ∧ criticalHeatBathPacket ε v (1 / τ) = 1 / 2 * criticalIsingVariance ε v

end Phi44Eps
