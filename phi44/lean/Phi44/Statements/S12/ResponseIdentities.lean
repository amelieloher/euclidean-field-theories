module

public import Phi44.Defs.S12.Setup

/-!
# The decomposition (e.WR) and the identities (e.identities) of the response (paper, lines 359–373, 4103–4118)
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Phi44

/-- **Text statement (e.WR), (e.identities)** (paper lines 363–373 and 4116–4118, proved at lines 4103–4118).

Paper: *`Z_R = α_R(p) X + W_R`, `ΠW_R = 0`* (e.WR, with `Π` the projection on the closed span of the spins); *testing (e.ZR) with
`X` gives `𝒜_R(p) = ‖X‖⁻² + R⁻² α_R(p)`*; and (e.identities) *`R ∂α_R/∂R = 2R⁻²‖W_R‖²` and `-ℒZ_R = ‖X‖⁻²X - R⁻²W_R`.*

The Lean definitions take `α_R = Re⟨X, Z_R⟩/‖X‖²` (`responseCoeff`) and `W_R = Z_R - α_R X` (`nonlinearResponse`). This statement
says that these are the paper's objects: `⟨X, Z_R⟩` is real and `W_R` is orthogonal to every spin `φ(x)` (so `ΠW_R = 0`; the spins
span a finite-dimensional space, which is closed), together with the identities.

Generality: as in `SecondDerivativeLocality.Stmt`, for every torus, bare mass and `g > 0` (the proof uses the translation invariance
of the Gibbs measure and the sector of `X`, not the tuning). `‖W_R‖² < ∞` is part of the conclusion. -/
def ResponseIdentities.Stmt : Prop :=
  ∀ (L : ℕ) [NeZero L] (mass g : ℝ), 0 < g →
  ∀ (k : TorusSite L) (A : ℝ → ℝ) (Z : ℝ → TorusField L → ℂ) (G : ℝ → TorusField L → TorusSite L → ℂ),
    IsResponseFamily (torusGibbs L mass g) (wave k) (waveCoeff k) A Z G → ∀ R : ℝ, 0 < R →
      let μ := torusGibbs L mass g
      let normX := (sqNorm μ (wave k)).toReal
      let W := nonlinearResponse μ (wave k) (Z R)
      (l2Inner μ (wave k) (Z R)).im = 0 ∧ OrthogonalToSpins μ W ∧ sqNorm μ W < ∞ ∧
      A R = normX⁻¹ + (R ^ 2)⁻¹ * responseCoeff μ (wave k) (Z R) ∧
      HasDerivAt (fun R' => responseCoeff μ (wave k) (Z R'))
        (2 * (sqNorm μ W).toReal / R ^ 3) R ∧
      IsWeakGenerator μ (Z R) (G R) (fun φ => -((normX⁻¹ : ℂ) * wave k φ - ((R ^ 2)⁻¹ : ℂ) * W φ))

end Phi44
