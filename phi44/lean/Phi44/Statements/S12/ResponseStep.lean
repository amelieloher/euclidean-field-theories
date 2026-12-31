module

public import Phi44.Defs.S12.Setup
public import Phi44.Defs.S9.TunedFlow
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Theorem 12.9 (`t.response`, paper line 4361): one step of the response
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace Phi44

/-- **Theorem 12.9** (`t.response`, paper lines 4360–4367, proof 4295–4337).

Paper: *Let `k ≥ 1` be an integer and `g` sufficiently small depending on `k`. Assume Hypothesis 12.6 with `m ≥ 2k`, and let
`ℓ_m ≤ R ≤ ℓ_{m+1}`. Then, with `j = m - k` and `σ = ℓ_j² R⁻²`,
(e.step) `‖W_R/R - √σ [(-ℒ_j^⊥ + σ)⁻¹ 𝓕_j](φ_j)‖ ≤ C b^{-2κk} δ_m`.*

Setting as in `AveragedGradients.Stmt` (the tuned torus of depth `M` of `T : TunedFlow D g`); the lag is `k₀` (the
momentum index is `k`). `𝓕_j` is `source` (e.source, line 4307).
`(-ℒ_j^⊥ + σ)⁻¹𝓕_j` is any `f` with `IsFormResolvent (levelLaw … j) (sectorPerp …) σ 𝓕_j f Gf`: `f` lies in the sector of `Y_j`
and is orthogonal to `Y_j`, has the weak gradient `Gf`, and `⟨∂h, ∂f⟩ + σ⟨h, f⟩ = ⟨h, 𝓕_j⟩` for every `h` of this space with a weak
gradient (the operator of the closed form `‖∂_j f‖²` on this space, line 4305). That `𝓕_j` lies in this space and that the
resolvent exists is `SourceResolvent.Stmt` (for every level `j ≤ M` and every `σ > 0`); it is unique,
`FormResolvent.ExistsUnique.Stmt`. So the quantification over `f` is not vacuous.

The norm is that of `L²` of the joint law of `φ` and `φ_j`: the law of `φ_j` (`levelLaw … j`) and, given `φ_j`, the law of the
spins (`spinsLawGiven`, the composition of the conditional laws, Markov property).

Order of the constants (paper lines 3851, 4362, 4908, 5064): `κ = D.kap`, the rest of the setup `D`, then
`C`, which does not depend on the lag `k₀`, then `k₀`, then `g` small depending on `k₀` (line 4362: "`g` sufficiently small
depending on `k`"). The deviation from this order concerns `l.twograd` only; here the order is kept.
The conditional law of the spins given `φ_j` is a probability measure at every field (`ChainDomination.Stmt`).

Form of the Lean statement: the square of the norm is a lower integral and is compared with the square of the bound. -/
def ResponseStep.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ k₀ : ℕ, 1 ≤ k₀ → ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g, ∀ M : ℕ, 1 ≤ M →
    ∀ (k : TorusSite (levelSide D.Q D.b M 0)) (A : ℝ → ℝ) (Z : ℝ → TorusField (levelSide D.Q D.b M 0) → ℂ)
      (G : ℝ → TorusField (levelSide D.Q D.b M 0) → TorusSite (levelSide D.Q D.b M 0) → ℂ),
    IsResponseFamily (spinLaw D.b D.Q M (T.lam M) g) (wave k) (waveCoeff k) A Z G →
    ∀ (m : ℕ) (hm : m ≤ M) (δ : ℕ → ℝ),
    ResponseHypothesis (depthChain D.b D.Q M (T.lam M) g) k Z D.kap m δ → 2 * k₀ ≤ m →
    ∀ R ∈ Set.Icc ((D.b : ℝ) ^ m) ((D.b : ℝ) ^ (m + 1)),
      let Ch := depthChain D.b D.Q M (T.lam M) g
      let μ := spinLaw D.b D.Q M (T.lam M) g
      let σ := ((D.b : ℝ) ^ (m - k₀)) ^ 2 / R ^ 2
      ∀ (f : TorusField (levelSide D.Q D.b M (m - k₀)) → ℂ)
        (Gf : TorusField (levelSide D.Q D.b M (m - k₀)) → TorusSite (levelSide D.Q D.b M (m - k₀)) → ℂ),
      IsFormResolvent (levelLaw D.b D.Q M (T.lam M) g (m - k₀))
          (sectorPerp (levelLaw D.b D.Q M (T.lam M) g (m - k₀)) (foldMomentum k)) σ
          (Ch.source k (m - k₀) ((Nat.sub_le m k₀).trans hm)) f Gf →
        ∫⁻ ψ, ∫⁻ φ, ‖nonlinearResponse μ (wave k) (Z R) φ / R - (Real.sqrt σ : ℂ) * f ψ‖ₑ ^ 2
            ∂Ch.spinsLawGiven (m - k₀) ((Nat.sub_le m k₀).trans hm) ψ ∂levelLaw D.b D.Q M (T.lam M) g (m - k₀) ≤
          ENNReal.ofReal ((C * (D.b : ℝ) ^ (-(2 * D.kap * k₀)) * δ m) ^ 2)

end Phi44
