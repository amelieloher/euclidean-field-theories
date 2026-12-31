module

public import Phi44.Defs.S9.FiniteVolume
public import Phi44.Defs.S8b.Flow
public import Phi44.Defs.S7b.HelfferSjostrand
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Real

/-!
# Proposition 9.3 (`p.twomasses`, paper line 2802): two masses at a stop
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace Phi44

/-- **Proposition 9.3** (`p.twomasses`, paper `phi44.tex` lines 2802–2813, proof 2743–2783, *Two masses at a stop*).

Paper: "There is `A ≥ 1` such that, for `K'` large depending on `A` and `g` small depending on `A` and `K'`, the following holds.
Let `1 ≤ n ≤ M`, let `θ'` be a last mass and `h ≥ 0`. At `λ = λ⁺_{n,M}(θ')`
(e.plus) `p_M(λ, h) − p_M(λ, 0) ≤ Cℓ_n²h²` and `∑_x E_{M,λ}[φ(0)φ(x)] ≤ Cℓ_n²`.
If moreover `M ≥ M₀(g, n)`, then at the mass `λ⁻_{n,M}` of Proposition 8.18
(e.minus) `p_M(λ⁻_{n,M}, h) − p_M(λ⁻_{n,M}, 0) ≥ c ℓ_n^{-1}(g^{-1} + n)^{-1/2} h − L^{-4} log 2`."

Objects. The torus of depth `M` has side `L = levelSide Q b M 0 = Q b^M` (`Q = L/ℓ_M`); `p_M` is `torusPressure L`,
`E_{M,λ}` is `torusGibbs L λ g` (Section 7); `ℓ_n = b^n`. The masses are not chosen; (e.plus) holds at every `λ`
with `IsStopMass b Q M θ g n θ' C̄ K' λ` (`λ⁺_{n,M}(θ')`, Theorem 8.15) and (e.minus) at every `λ` with
`IsBelowMass b Q M θ g n A C̄ K' λ` (`λ⁻_{n,M}`, Proposition 8.18), with the band constant `C̄` and the walls `K'`.
Their existence (and uniqueness) is asserted by `Phi44.TunedMass.Stmt` and `Phi44.BelowTunedMass.Stmt`.

Order of the constants (line 2799 and line 1661): the constants of Section 7.2 and `b` (odd,
large), `θ` (small), the even ratio `Q` with `Q² ≥ b²/θ`, and `K`; then `A`; then `C̄` and `K'` large (the pattern `∀ᶠ C̄, ∀ᶠ K'` of
Section 8; `C̄` is nondecreasing in `A`, line 2265); then `c`, `C` (which may depend on all of these except
`g`, line 1661); then `g` small; then the stop `n` and the depth threshold `M₀(g, n)`; then `M`, `θ'`, `h`. The constants of
Section 7.2 and `K` do not appear in the objects, so `∀ᶠ ϱ, …` in front would be equivalent to the statement without them; they
are fixed inside the proof (as in the statements of Section 8 on the same objects). The prefix `b, θ, Q, A, C̄, K'` combines with
`TunedSetup.Eventually` (the setup of `TunedFlow`): both put `C̄`, `K'` under `∀ᶠ … atTop` after `Q`.

The statement reads `torusPressure` (the logarithm of the Bochner integral `torusPartition`) and `torusGibbs`;
it asserts at both masses, for the field `h` and for `0`, that `e^{-H}` has a finite positive normaliser (`HasGibbsDensity`),
and that the correlations `φ(0)φ(x)` are integrable under `torusGibbs` at `λ⁺` (so the sum of correlations is the paper's).
`IsStopMass`, `IsBelowMass` read `flowEnergy`; for `g > 0` it is the paper's by `Phi44.FlowDomain.Stmt`.

Differences of form. The last mass `θ' ∈ [b⁻²θ, θ]` and `1 ≤ n ≤ M` are explicit binders. `M₀` depends on `g` and `n` only
(and on the fixed setup); it is not used in (e.plus). -/
def TwoMassesAtStop.Stmt : Prop :=
  ∀ᶠ b : ℕ in atTop, ∀ [NeZero b], Odd b →
  ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
  ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ Cbar in atTop, ∀ᶠ K' in atTop, ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
  ∀ n : ℕ, 1 ≤ n → ∃ M₀ : ℕ, ∀ M : ℕ, n ≤ M → ∀ θ' ∈ Set.Icc (θ / (b : ℝ) ^ 2) θ, ∀ h : ℝ, 0 ≤ h →
    -- (e.plus) at every `λ⁺_{n,M}(θ')`
    (∀ lam : ℝ, IsStopMass b Q M θ g n θ' Cbar K' lam →
      HasGibbsDensity (torusFieldEnergy (levelSide Q b M 0) lam g h) ∧
      HasGibbsDensity (torusFieldEnergy (levelSide Q b M 0) lam g 0) ∧
      HasGibbsDensity (gibbsEnergy (levelSide Q b M 0) lam g) ∧
      (∀ x, Integrable (fun φ : TorusField (levelSide Q b M 0) => φ 0 * φ x)
        (torusGibbs (levelSide Q b M 0) lam g)) ∧
      torusPressure (levelSide Q b M 0) lam g h - torusPressure (levelSide Q b M 0) lam g 0 ≤
        C * ((b : ℝ) ^ n) ^ 2 * h ^ 2 ∧
      ∑ x, ∫ φ, φ 0 * φ x ∂torusGibbs (levelSide Q b M 0) lam g ≤ C * ((b : ℝ) ^ n) ^ 2) ∧
    -- (e.minus) at every `λ⁻_{n,M}`, for `M ≥ M₀(g, n)`
    (M₀ ≤ M → ∀ lam : ℝ, IsBelowMass b Q M θ g n A Cbar K' lam →
      HasGibbsDensity (torusFieldEnergy (levelSide Q b M 0) lam g h) ∧
      HasGibbsDensity (torusFieldEnergy (levelSide Q b M 0) lam g 0) ∧
      c * ((b : ℝ) ^ n)⁻¹ * (g⁻¹ + n) ^ (-(1 / 2 : ℝ)) * h - Real.log 2 / ((levelSide Q b M 0 : ℕ) : ℝ) ^ 4 ≤
        torusPressure (levelSide Q b M 0) lam g h - torusPressure (levelSide Q b M 0) lam g 0)

end Phi44
