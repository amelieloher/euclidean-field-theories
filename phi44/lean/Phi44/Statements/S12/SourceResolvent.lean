module

public import Phi44.Defs.S12.Setup
public import Phi44.Defs.S9.TunedFlow
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# The source `𝓕_j` and its resolvent (paper, e.source, lines 4300–4308; used at 4291, 4359, 4580, 4691–4711)
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace Phi44

/-- **Text statement (e.source)** (paper lines 4300–4308): *`ℒ_j^⊥` is the operator of the closed form `-‖∂_j f‖²` on the functions
`f` of `φ_j` in the sector of `Y_j` which are orthogonal to `Y_j`. The nonlinear part of the force at level `j` is
`𝓕_j = Π_{Y_j}^⊥(B̂_j(p) ℒ_j Y_j + ℓ_j ‖X‖⁻² E[X | φ_j])`.* The paper then applies `(-ℒ_j^⊥ + σ)⁻¹` to `𝓕_j` (Theorem 12.9, line
4365; Section 13, lines 4767–4787 with the rate `s`), which presumes that `𝓕_j` is a vector of that space.

Lean form: on the tuned torus of depth `M` of `T : TunedFlow D g`
for every momentum index `k` and level `j ≤ M`:
* the literal formula `source` reads true reciprocals: `X ∈ L²` with `‖X‖ > 0` (spins) and `‖Y_j‖ > 0` (level `j`);
* `𝓕_j = source k j` lies in `sectorPerp` (so `Y_j ∈ L²`, `𝓕_j ∈ L²`, in the sector of `Y_j`, orthogonal to `Y_j`);
* for every `σ > 0` the resolvent `(-ℒ_j^⊥ + σ)⁻¹𝓕_j` exists (`IsFormResolvent`; unique by `FormResolvent.ExistsUnique.Stmt`).
So `ResponseStep.Stmt` and the statements of Section 13 that quantify over this resolvent are not vacuous.

Why it is true: `‖X‖, ‖Y_j‖ > 0` and `X, Y_j ∈ L²` are (S4) of `FlowExports.Stmt`; `ℒ_j Y_j` (classical, `Y_j` linear and
`H_j` smooth) and `E[X | φ_j]` lie in `L²` by (S4) and (S5); both are in the sector of `Y_j` by the translation covariance of the
chain (a shift of the spins by `ℓ_j a` is the shift of `φ_j` by `a`); `Π_{Y_j}^⊥` preserves the sector. The existence of the resolvent
is `FormResolvent.ExistsUnique.Stmt` with `HasGibbsDensity` of `H_j` (`FlowDomain.Stmt`) and the continuity of `H_j` (`IsFlowCoords`:
`H_j` is of class `C⁸`). No constant occurs; the setup and `g` are as in `ResponseComparison.Stmt`. -/
def SourceResolvent.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g, ∀ M : ℕ, 1 ≤ M →
    let Ch := depthChain D.b D.Q M (T.lam M) g
    let μ := spinLaw D.b D.Q M (T.lam M) g
    ∀ (k : TorusSite (levelSide D.Q D.b M 0)) (j : ℕ) (hj : j ≤ M),
      let μj := levelLaw D.b D.Q M (T.lam M) g j
      let S := sectorPerp μj (foldMomentum k)
      MemLp (wave k) 2 μ ∧ 0 < sqNorm μ (wave k) ∧
      0 < sqNorm μj (wave (foldMomentum k : TorusSite (levelSide D.Q D.b M j))) ∧
      Ch.source k j hj ∈ S ∧
      ∀ σ : ℝ, 0 < σ → ∃ (f : TorusField (levelSide D.Q D.b M j) → ℂ)
        (Gf : TorusField (levelSide D.Q D.b M j) → TorusSite (levelSide D.Q D.b M j) → ℂ),
        IsFormResolvent μj S σ (Ch.source k j hj) f Gf

end Phi44
