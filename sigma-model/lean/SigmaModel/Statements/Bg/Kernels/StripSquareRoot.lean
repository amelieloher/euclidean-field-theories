module

public import SigmaModel.Statements.Bg.Kernels.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# b.strip-division, square roots of edge symbols

Users are `l.obs.isometry/maps` (L933–L937, L996–L1009) and `l.count.incline`
(L6742–L6746). The analytic matrix is the corrected lift minus `c₀ I`.
The common bounds on the lift and the choice of `c₀` supply the strip entry bound and
real-axis coercivity. Only a two-by-two matrix and scalar square roots are used.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace SigmaModel.Bg

/-- Literal principal-root formula for a two-by-two matrix in its domain. -/
noncomputable def sqrtMatrixTwo (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let δ := A.det ^ (1 / 2 : ℂ)
  let τ := (A.trace + 2 * δ) ^ (1 / 2 : ℂ)
  τ⁻¹ • (A + δ • (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- Common hypotheses for the positive square-root formulas. A scalar symbol such
as `a₂` can be supplied as a scalar multiple of the identity. -/
def IsPositiveStripTwo (a B γ : ℝ) (A : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (∀ i j, StripSymbol a B (fun p => A p i j)) ∧
  ∀ p : Fin 2 → ℝ,
    let M := A (fun μ => (p μ : ℂ))
    M.IsHermitian ∧ IsKernelCoercive M γ

/-- On a uniform smaller strip the explicit root and its inverse are bounded holomorphic
symbols. The smaller width and the common entry bound depend only on `a, B, γ`. -/
def StripSquareRoot.Stmt : Prop :=
  ∀ (a B γ : ℝ), 0 < a → 0 < B → 0 < γ →
    ∃ a' C : ℝ, 0 < a' ∧ a' < a ∧ 0 < C ∧
      ∀ A : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ, IsPositiveStripTwo a B γ A →
        let S := fun p => sqrtMatrixTwo (A p)
        (∀ p ∈ momentumStrip a', IsUnit (S p) ∧ S p * S p = A p) ∧
        (∀ i j, StripSymbol a' C (fun p => S p i j) ∧
          StripSymbol a' C (fun p => (S p)⁻¹ i j)) ∧
        ∀ p : Fin 2 → ℝ,
          let M := S (fun μ => (p μ : ℂ))
          M.IsHermitian ∧ IsKernelCoercive M (Real.sqrt γ)

/-- The comparison at L6816–L6821 uses two symbols in the same positive strip class.
The smaller width `a'` and Lipschitz constant `C` depend only on `a, B, γ`.
The input difference bound `ε` comes from the lift comparison on the common strip. -/
def StripSquareRootDifference.Stmt : Prop :=
  ∀ (a B γ : ℝ), 0 < a → 0 < B → 0 < γ →
    ∃ a' C : ℝ, 0 < a' ∧ a' < a ∧ 0 < C ∧
      ∀ (A F : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ),
        IsPositiveStripTwo a B γ A → IsPositiveStripTwo a B γ F →
        ∀ ε : ℝ, 0 ≤ ε → (∀ p ∈ momentumStrip a, ∀ i j, ‖A p i j - F p i j‖ ≤ ε) →
          ∀ i j, StripSymbol a' (C * ε)
            (fun p => sqrtMatrixTwo (A p) i j - sqrtMatrixTwo (F p) i j)

end SigmaModel.Bg
