module

public import SigmaModel.Statements.Bg.Kernels.StripSquareRoot
public import Mathlib.Analysis.Matrix.PosDef

/-!
# b.matrix-lipschitz

The pair norm gives the product estimates in the two-grid comparison at L6788–L6857.
`p.count.rotation/continuity` supplies the common positive spectral bound from the
window estimate at L7073 and the covariance bound at L7082–L7087. The complex
two-by-two root difference at L6816–L6821 is already
`StripSquareRootDifference.Stmt` and uses the common positive strip class.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace SigmaModel.Bg

/-- Two norms and one scaled difference, using the same ring norm for both runs. -/
noncomputable def pairNorm {A : Type*} [NormedRing A] (ρ : ℝ) (x : A × A) : ℝ :=
  max ‖x.1‖ ‖x.2‖ + ρ⁻¹ * ‖x.1 - x.2‖

/-- Applies to real or complex data and to any given submultiplicative ring norm. -/
def PairNorm.Stmt : Prop :=
  ∀ (A : Type) [NormedRing A] (ρ : ℝ), 0 < ρ →
    ∀ x y : A × A, pairNorm ρ (x * y) ≤ pairNorm ρ x * pairNorm ρ y

/-- The constant depends only on the matrix size, the positive lower spectral bound and
the entry bound. Finite window and density matrices supply these bounds at L7073–L7087.
The empty matrix has determinant one and zero logarithm. -/
def MatrixLipschitz.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (c B : ℝ), 0 < c → 0 ≤ B →
    ∃ C : ℝ, 0 < C ∧
    ∀ (A D : Matrix ι ι ℝ), A.IsHermitian → D.IsHermitian →
      (∀ x : ι → ℝ, c * (∑ i, x i ^ 2) ≤ ∑ i, x i * (A *ᵥ x) i) →
      (∀ x : ι → ℝ, c * (∑ i, x i ^ 2) ≤ ∑ i, x i * (D *ᵥ x) i) →
      (∀ i j, |A i j| ≤ B ∧ |D i j| ≤ B) →
      0 < A.det ∧ 0 < D.det ∧
      ∀ ε : ℝ, 0 ≤ ε → (∀ i j, |A i j - D i j| ≤ ε) →
        (∀ i j, |A⁻¹ i j - D⁻¹ i j| ≤ C * ε) ∧
        |A.det - D.det| ≤ C * ε ∧
        |Real.log A.det - Real.log D.det| ≤ C * ε ∧
        |(Real.sqrt A.det)⁻¹ - (Real.sqrt D.det)⁻¹| ≤ C * ε

/-- Matrix logarithm comparison in counting square norm, for any two supplied
orthogonal diagonalizations. This covers the logarithms of the positive windows
at L7073. The lower spectral bound gives the explicit constant; the eigenbases
are supplied by Mathlib's spectral theorem. -/
def MatrixLogLipschitz.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (c : ℝ), 0 < c →
    ∀ (U V : Matrix ι ι ℝ) (a b : ι → ℝ), Uᵀ * U = 1 → Vᵀ * V = 1 →
      (∀ i, c ≤ a i ∧ c ≤ b i) →
      let A := U * Matrix.diagonal a * Uᵀ
      let D := V * Matrix.diagonal b * Vᵀ
      let P := U * Matrix.diagonal (Real.log ∘ a) * Uᵀ
      let Q := V * Matrix.diagonal (Real.log ∘ b) * Vᵀ
      (∑ i, ∑ j, (P i j - Q i j) ^ 2) ≤ (c⁻¹) ^ 2 * ∑ i, ∑ j, (A i j - D i j) ^ 2

end SigmaModel.Bg
