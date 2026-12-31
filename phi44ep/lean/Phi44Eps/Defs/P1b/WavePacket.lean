module

public import Phi44Eps.Defs.P1b.CriticalDynamicsDefs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Wave packets and the half-time (paper, lines 377–382)

"Fix a smooth even function `ψ : ℝ³ → ℝ` with support in `{1 ≤ |q| ≤ 1.1}` and `∫ψ² = (2π)³`. For `L ≥ 1` let `v_L` be the function on `ℤ³`
with the Fourier transform `L^{3/2} ψ(Lp)`, and let `X_L(t) = ∑ₓ v_L(x) φ(t,x)` and `V_L = 𝔼[X_L(0)²]`. The half-time `τ_L` is the solution
of (e.packet)."

* `PacketProfile`: the functions `ψ`. The paper fixes one of them; the statements hold for every one.
* `packetWave ψ L x = v_L(x) = (2π)⁻³ ∫_{[-π,π]³} L^{3/2} ψ(Lp) cos(p·x) dp`, the inverse Fourier transform with the paper's normalisation
  (`f(x) = (2π)⁻³ ∫ f̂(p) e^{ip·x} dp`, as for the kernels of the core). The sine part vanishes because `ψ` is even. For `L ≥ 1` the support of
  `p ↦ ψ(Lp)` lies in `|p| ≤ 1.1 < π`.
* `packetCorr φ P v t = 𝔼[X_v(0) X_v(t)]` with `X_v(t) = ∑ₓ v(x) φ(t,x)`, so `V_L = packetCorr φ P v_L 0`.
* `IsHalfTime φ P v τ`: `τ ∈ (0,∞)` solves (e.packet). The half-time is an object defined by a property, so it is quantified over;
  Theorem G asserts that there is exactly one for every `L ≥ 1`.
* `HasPacketCorr φ P v`: the sums and the expectations in (e.packet) converge.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace Phi44Eps

variable {Ω : Type*} [MeasurableSpace Ω]

open scoped ContDiff in
/-- The profile of the wave packets (line 377): a smooth even function `ψ : ℝ³ → ℝ` with support in `{1 ≤ |q| ≤ 1.1}` and
`∫ ψ² = (2π)³`. -/
structure PacketProfile where
  /-- The function `ψ`. -/
  toFun : Space → ℝ
  contDiff : ContDiff ℝ ∞ toFun
  even : ∀ q, toFun (-q) = toFun q
  support_subset : Function.support toFun ⊆ {q | 1 ≤ ‖q‖ ∧ ‖q‖ ≤ 1.1}
  integral_sq : ∫ q, toFun q ^ 2 = (2 * Real.pi) ^ 3

/-- The wave packet `v_L` (line 377), for `L ≥ 1`: the function on `ℤ³` with the Fourier transform `L^{3/2} ψ(Lp)`. -/
def packetWave (ψ : PacketProfile) (L : ℝ) (x : Site) : ℝ :=
  (2 * Real.pi)⁻¹ ^ 3 * ∫ p in brillouinZone, L ^ (3 / 2 : ℝ) * ψ.toFun (L • p) * Real.cos (momentumDot p x)

/-- `𝔼[X_v(0) X_v(t)]` with `X_v(t) = ∑ₓ v(x) φ(t,x)` (line 379). -/
def packetCorr (φ : ℝ≥0 → Ω → Field) (P : Measure Ω) (v : Field) (t : ℝ) : ℝ :=
  observableCorr φ P (fieldPairing v) (fieldPairing v) t

/-- The sums `X_v(t) = ∑ₓ v(x) φ(t,x)` converge absolutely almost surely at every time, and the products `X_v(0) X_v(t)` are integrable. -/
structure HasPacketCorr (φ : ℝ≥0 → Ω → Field) (P : Measure Ω) (v : Field) : Prop where
  summable : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, Summable fun x => |v x * φ t ω x|
  integrable : ∀ t : ℝ≥0, Integrable (fun ω => fieldPairing v (φ 0 ω) * fieldPairing v (φ t ω)) P

/-- `τ` is a half-time of the wave `v` (e.packet, line 379): `0 < τ < ∞` and
`τ⁻¹ ∫₀^∞ e^{-t/τ} 𝔼[X_v(0) X_v(t)] dt = ½ 𝔼[X_v(0)²]`, with a convergent integral. -/
structure IsHalfTime (φ : ℝ≥0 → Ω → Field) (P : Measure Ω) (v : Field) (τ : ℝ) : Prop where
  pos : 0 < τ
  integrableOn : IntegrableOn (fun t => Real.exp (-t / τ) * packetCorr φ P v t) (Set.Ioi 0)
  eq : τ⁻¹ * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / τ) * packetCorr φ P v t = 1 / 2 * packetCorr φ P v 0

end Phi44Eps
