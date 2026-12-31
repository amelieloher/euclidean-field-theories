module

public import Phi44.Defs.S12.Setup
public import Phi44.Defs.S9.TunedFlow
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Proposition 12.7 (`p.average`, paper line 4218): averaged gradients
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace Phi44

/-- **Proposition 12.7** (`p.average`, paper lines 4217–4229, proof 4157–4220).

Paper: *Under Hypothesis 12.6, for `0 ≤ i ≤ m` and `i ≤ n ≤ M`,
(e.average) `‖E[∂Z_{ℓ_i} - ∂X | φ_n]‖ ≤ C δ_i b^{-4κ(n-i)}`.
If `p = 0`, then for every site `x` also (e.averagesite) `L² ‖E[∂_x(Z_{ℓ_i} - X) | φ_n]‖ ≤ C δ_i b^{-4κ(n-i)}`.*

Setting as in `ResponseComparison.Stmt`: the tuned torus of depth `M` of `T : TunedFlow D g`, the spin wave
`X = wave k`, its response family `(A, Z, G)`.
`ResponseHypothesis` is Hypothesis 12.6 for the chain `depthChain` of the tuned torus. `E[· | φ_n]` of a function of the spins is
`spinsTo` (the composition of the conditional laws, true integrals at every field by `ChainDomination.Stmt`), the norm is that
of `L²` of the law `levelLaw … n` of `φ_n`.

Order of the constants: the power `κ` of Hypothesis 12.6 is absolute, small, and fixed before `b`
(line 3849: "`ϱ''` and `κ` are absolute and are fixed first"; `κ = D.kap`, the first number of the setup `D`); then the rest
of the setup; then `C`, which does
not depend on `g`, `M`, the momentum, `m`, the numbers `δ_i`, `i`, `n`, `x`; then `g`.

Form of the Lean statement.
* Norms are compared squared, in `[0, ∞]`. `b^{-4κ(n-i)}` is a real power.
* `p = 0` is `k = 0`; `L = levelSide Q b M 0`. -/
def AveragedGradients.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g, ∀ M : ℕ, 1 ≤ M →
    ∀ (k : TorusSite (levelSide D.Q D.b M 0)) (A : ℝ → ℝ) (Z : ℝ → TorusField (levelSide D.Q D.b M 0) → ℂ)
      (G : ℝ → TorusField (levelSide D.Q D.b M 0) → TorusSite (levelSide D.Q D.b M 0) → ℂ),
    IsResponseFamily (spinLaw D.b D.Q M (T.lam M) g) (wave k) (waveCoeff k) A Z G →
    ∀ (m : ℕ) (δ : ℕ → ℝ),
    ResponseHypothesis (depthChain D.b D.Q M (T.lam M) g) k Z D.kap m δ →
    ∀ i ≤ m, ∀ (n : ℕ) (_ : i ≤ n) (hn : n ≤ M),
      let Ch := depthChain D.b D.Q M (T.lam M) g
      let rate := (D.b : ℝ) ^ (-(4 * D.kap * ((n : ℝ) - i)))
      -- e.average
      sqNormField (levelLaw D.b D.Q M (T.lam M) g n)
          (Ch.spinsToField n hn fun φ x => G ((D.b : ℝ) ^ i) φ x - waveCoeff k x) ≤
        ENNReal.ofReal ((C * δ i * rate) ^ 2) ∧
      -- e.averagesite
      (k = 0 → ∀ x : TorusSite (levelSide D.Q D.b M 0),
        sqNorm (levelLaw D.b D.Q M (T.lam M) g n)
            (Ch.spinsTo n hn fun φ => G ((D.b : ℝ) ^ i) φ x - waveCoeff k x) ≤
          ENNReal.ofReal ((C * δ i * rate / (levelSide D.Q D.b M 0 : ℝ) ^ 2) ^ 2))

end Phi44
