module

public import Phi44.Defs.S12.Setup
public import Phi44.Defs.S9.TunedFlow
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Lemma 12.8 (`l.testing`, paper line 4322): the tested equation
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace Phi44

/-- **Lemma 12.8** (`l.testing`, paper lines 4321–4334, proof 4262–4284; the hypothesis on `σ` as in the second version of the
paper).

Paper: *Let `0 ≤ j ≤ M`, let `ᾱ ≥ 1/2`, and let `R` be a length with `σ = ℓ_j² R⁻² ≥ g_j`. Let `z` be a function of `φ_j` in the
sector of `Y_j`, orthogonal to `Y_j`, with `‖z‖ ≤ 1`, and let `f = (-ℒ_j^⊥ + ᾱσ)⁻¹ z` and `v = ∂_j f`. Then
`σ‖f‖ + √σ‖v‖ + ‖ℒ_j f‖ ≤ C`, and
(e.tested) `⟨z, E[W_R | φ_j]⟩/ℓ_j - ⟨v, 𝒟_{j,ᾱ} W_R⟩ = ᾱ ⟨f, α_R B̂_j(p) ℒ_j Y_j + ℓ_j E[X | φ_j]/‖X‖²⟩`.
Moreover, for every length `R' > 0`,
(e.testedR) `⟨v, 𝒟_{j,ᾱ} W_{R'}⟩ = ⟨-ℒ_j f, E[W_{R'} | φ_j]⟩/ℓ_j - ᾱ ⟨v, E[B_j(∂Z_{R'} - ∂X) | φ_j]⟩
- ᾱ (α_{R'} - 1) B̂_j(p) ⟨f, ℒ_j Y_j⟩`.*

Setting as in `ResponseComparison.Stmt` (the tuned torus of depth `M` of `T : TunedFlow D g`; `g_j = T.coup M j`).
Objects at the level `j`: the law `levelLaw … j` of `φ_j`, the wave
`Y_j = wave (foldMomentum k)` (momentum `ℓ_j p` modulo `2π`), the space `sectorPerp` of the functions in its sector orthogonal to
it, `ℒ_j Y_j = generator H_j Y_j` (classical: `Y_j` is linear and `H_j` smooth), `B̂_j(p) = blockSymbol ℓ_j k`, `B_j = spinBlockSum`,
`𝒟_{j,ᾱ} = gradDifference` (e.difference), `E[· | φ_j] = spinsTo`. `f` is any solution of the form equation
(`IsFormResolvent`, see `ResponseStep.Stmt`) with the weak gradient `v`; `ℒ_j f` is any `h` with `IsWeakGenerator` (the full
generator: `⟨∂ψ, v⟩ = -⟨ψ, h⟩` for every `ψ` with a weak gradient). `∂W_R = nonlinearResponseGrad`.

Order of the constants: the setup, then `C`, then `g`. `C` does not depend on `ᾱ`, `R`, `R'`,
`j`, the momentum, `z`.

Form of the Lean statement.
* The bound has two parts: `ℒ_j f` exists (`f` is in the domain of the generator), and every such `h` satisfies the bound. The
  identities hold for every such `h`.
* `‖·‖` of an element of `L²` is `√(sqNorm …).toReal`; the norms are finite since the functions lie in `L²`.
* `z ∈ sectorPerp` contains `z ∈ L²` and `Y_j ∈ L²`, so the pairings
  are true integrals. The resolvent `f` exists for every such `z` (`FormResolvent.ExistsUnique.Stmt`, with `HasGibbsDensity` of
  `H_j` from `FlowDomain.Stmt`).
* The proof moves the derivative to the spins by (e.lift) with `i = -1`, `m = j` applied to the resolvent `f`, which has only a
  weak gradient: `LiftGradient.Weak.Stmt` (line 4351). -/
def TestedEquation.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g, ∀ M : ℕ, 1 ≤ M →
    ∀ (k : TorusSite (levelSide D.Q D.b M 0)) (A : ℝ → ℝ) (Z : ℝ → TorusField (levelSide D.Q D.b M 0) → ℂ)
      (G : ℝ → TorusField (levelSide D.Q D.b M 0) → TorusSite (levelSide D.Q D.b M 0) → ℂ),
    IsResponseFamily (spinLaw D.b D.Q M (T.lam M) g) (wave k) (waveCoeff k) A Z G →
    ∀ (j : ℕ) (hj : j ≤ M) (αbar : ℝ), 1 / 2 ≤ αbar → ∀ R : ℝ, 0 < R →
    T.coup M j ≤ ((D.b : ℝ) ^ j) ^ 2 / R ^ 2 →
      let Ch := depthChain D.b D.Q M (T.lam M) g
      let μ := spinLaw D.b D.Q M (T.lam M) g
      let μj := levelLaw D.b D.Q M (T.lam M) g j
      let ℓj := (D.b : ℝ) ^ j
      let σ := ℓj ^ 2 / R ^ 2
      let Yj := wave (foldMomentum k : TorusSite (levelSide D.Q D.b M j))
      let LY := generator (flowEnergy D.b D.Q M (T.lam M) g j) Yj
      let Bhat := (blockSymbol ℓj k : ℂ)
      let normX := (sqNorm μ (wave k)).toReal
      let W := fun R : ℝ => nonlinearResponse μ (wave k) (Z R)
      let α := fun R : ℝ => responseCoeff μ (wave k) (Z R)
      let gradW := fun R : ℝ => nonlinearResponseGrad μ (wave k) (Z R) (G R) (waveCoeff k)
      ∀ z ∈ sectorPerp μj (foldMomentum k), sqNorm μj z ≤ 1 →
      ∀ (f : TorusField (levelSide D.Q D.b M j) → ℂ) (v : TorusField (levelSide D.Q D.b M j) → TorusSite (levelSide D.Q D.b M j) → ℂ),
      IsFormResolvent μj (sectorPerp μj (foldMomentum k)) (αbar * σ) z f v →
        -- the bound
        (∃ h, IsWeakGenerator μj f v h) ∧
        (∀ h, IsWeakGenerator μj f v h →
          σ * Real.sqrt (sqNorm μj f).toReal + Real.sqrt σ * Real.sqrt (sqNormField μj v).toReal +
            Real.sqrt (sqNorm μj h).toReal ≤ C) ∧
        -- e.tested
        l2Inner μj z (Ch.spinsTo j hj (W R)) / (ℓj : ℂ) -
            l2InnerField μj v (Ch.gradDifference j hj αbar (W R) (gradW R)) =
          (αbar : ℂ) * l2Inner μj f (fun φ =>
            (α R : ℂ) * Bhat * LY φ + (ℓj : ℂ) * Ch.spinsTo j hj (wave k) φ / (normX : ℂ)) ∧
        -- e.testedR
        ∀ h, IsWeakGenerator μj f v h → ∀ R' : ℝ, 0 < R' →
          l2InnerField μj v (Ch.gradDifference j hj αbar (W R') (gradW R')) =
            l2Inner μj (fun φ => -h φ) (Ch.spinsTo j hj (W R')) / (ℓj : ℂ) -
              (αbar : ℂ) * l2InnerField μj v (Ch.spinsToField j hj fun ψ y =>
                ∑ x, (Ch.spinBlockSum j hj y x : ℂ) * (G R' ψ x - waveCoeff k x)) -
              (αbar : ℂ) * ((α R' - 1 : ℝ) : ℂ) * Bhat * l2Inner μj f LY

end Phi44
