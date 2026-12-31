module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt

/-!
# b.powers-stormer

`l.field.coupling` applies the estimate to the covariance matrices of size `nJ`
at L8205–L8209 and L8224–L8234. Their positive square roots are supplied by
positive semidefiniteness. Using the roots as inputs accommodates singular and zero
covariances. The coefficient is exactly the square root of the matrix dimension.
-/

@[expose] public section

open BigOperators

namespace SigmaModel.Bg

/-- Squared Frobenius distance of positive roots, compared to the Frobenius distance
of their squares. The formulation also applies to two given roots of PSD matrices. -/
def PowersStormer.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A B U V : Matrix ι ι ℝ),
    A.PosSemidef → B.PosSemidef → A * A = U → B * B = V →
    (∑ i, ∑ j, (A i j - B i j) ^ 2) ≤
      Real.sqrt (Fintype.card ι) * Real.sqrt (∑ i, ∑ j, (U i j - V i j) ^ 2)

end SigmaModel.Bg
