module

public import Phi44.Defs.S7.Reference
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Background: the matrices of the reference are positive definite (paper lines 592–608)
-/

@[expose] public section

namespace Phi44

/-- **Background** (used implicitly at paper lines 592–608, 647–658): on every torus the smoothing `B = 1 + Δ/64` is positive
definite (its symbol is `1 - ω/64 ≥ 3/4`); for `ν, t > 0` the energy matrix `ν(-Δ)B⁻¹ + tℓ_m⁻²` of `φ_0` and the covariance
`C_m(ν, t)` are positive definite. Hence the inverses `B⁻¹`, `C_0`, `C_m⁻¹`, `Γ_m` of `Defs/Reference` are true inverses (the
last because `C_m⁻¹ + T*T` is positive definite). Not a numbered statement of the paper; proof: Fourier diagonalisation, or
`-Δ ≤ 16` and the commutation of `Δ` and `B`. -/
def ReferenceMatrices.posDef.Stmt : Prop :=
  ∀ (N : ℕ) [NeZero N], (smoothing N).PosDef ∧
    ∀ (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ), 0 < ν → 0 < t →
      (refEnergy b m N ν t).PosDef ∧ (refCov b m N ν t).PosDef

end Phi44
