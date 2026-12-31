module

public import Phi44.Defs.S12.Setup
public import Phi44.Defs.S9.TunedFlow
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Theorem 12.10 (`t.cbound`, paper line 4414): the response up to a wavelength
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace Phi44

/-- **Theorem 12.10** (`t.cbound`, paper lines 4413–4424, proof 4352–4366).

Paper: *Let `g` be sufficiently small, `0 ≤ m ≤ M`, and let the momentum satisfy `ω(p) ≤ ℓ_m⁻²`. Then Hypothesis 12.6 holds with
`δ_i = C g_i`, and for `ℓ_m ≤ R ≤ ℓ_{m+1}` (e.cbound) `‖W_R‖ ≤ C g_m R` and `α_R(p) ≤ 1 + Cg`. If `p = 0`, then for every site `x`
and `m ≤ n ≤ M`, `L² ‖E[∂_x(Z_{ℓ_m} - X) | φ_n]‖ ≤ C g_m b^{-4κ(n-m)}`.*

Setting as in `AveragedGradients.Stmt`: the tuned torus of depth `M` of a tuned flow `T : TunedFlow D g` (`Defs/S9/TunedFlow.lean`): side
`L = Q b^M`, bare mass `λ_M = T.lam M` (`IsTunedMass`, Theorem 8.15, which asserts that it exists and is unique), couplings
`g_j = T.coup M j` and stiffnesses `ν_j = T.nu M j` (coordinates with the masses `t_j = schedAt b M θ j`, `IsFlowCoords`);
`TunedFlowExists.Stmt` makes the quantification non-vacuous. `g_i = T.coup M i`.
The conditional expectations given `φ_n` are true integrals at every field (`ChainDomination.Stmt`).

Order of the constants: `κ = D.kap`, then the rest of the setup `D`, then `C`, then `g`. The lag `k` and the amplitude `D` of the
induction of the proof are fixed inside the proof after `C` of Theorem 12.9 and before `g`; they do not occur in the statement.
`C` does not depend on `g`, `M`, `m`, the momentum, `R`, `n`, `x`.

Form of the Lean statement.
* `ω(p) ≤ ℓ_m⁻²` is `omegaSymbol (torusMomentum k) ≤ (b^m)⁻²`; `ω` is `2π`-periodic, so the representative of the momentum does
  not matter. Norms are compared squared. -/
def ResponseUpToWavelength.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g, ∀ M : ℕ, 1 ≤ M →
    ∀ m ≤ M, ∀ k : TorusSite (levelSide D.Q D.b M 0),
    omegaSymbol (torusMomentum k) ≤ (((D.b : ℝ) ^ m) ^ 2)⁻¹ →
    ∀ (A : ℝ → ℝ) (Z : ℝ → TorusField (levelSide D.Q D.b M 0) → ℂ)
      (G : ℝ → TorusField (levelSide D.Q D.b M 0) → TorusSite (levelSide D.Q D.b M 0) → ℂ),
    IsResponseFamily (spinLaw D.b D.Q M (T.lam M) g) (wave k) (waveCoeff k) A Z G →
      let Ch := depthChain D.b D.Q M (T.lam M) g
      let μ := spinLaw D.b D.Q M (T.lam M) g
      ResponseHypothesis Ch k Z D.kap m (fun i => C * T.coup M i) ∧
      -- e.cbound
      (∀ R ∈ Set.Icc ((D.b : ℝ) ^ m) ((D.b : ℝ) ^ (m + 1)),
        sqNorm μ (nonlinearResponse μ (wave k) (Z R)) ≤ ENNReal.ofReal ((C * T.coup M m * R) ^ 2) ∧
        responseCoeff μ (wave k) (Z R) ≤ 1 + C * g) ∧
      -- zero momentum
      (k = 0 → ∀ (n : ℕ) (_ : m ≤ n) (hn : n ≤ M) (x : TorusSite (levelSide D.Q D.b M 0)),
        sqNorm (levelLaw D.b D.Q M (T.lam M) g n)
            (Ch.spinsTo n hn fun φ => G ((D.b : ℝ) ^ m) φ x - waveCoeff k x) ≤
          ENNReal.ofReal ((C * T.coup M m * (D.b : ℝ) ^ (-(4 * D.kap * ((n : ℝ) - m))) / (levelSide D.Q D.b M 0 : ℝ) ^ 2) ^ 2))

end Phi44
