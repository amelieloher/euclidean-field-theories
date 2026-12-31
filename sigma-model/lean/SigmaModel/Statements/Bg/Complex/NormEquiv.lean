module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Complex.Basic

/-!
# b.normequiv

`p.mass.comparison` takes coefficients in real directions of complex cumulant
polynomials (L6512–L6517, L6542–L6553). After discarding unused coordinates, the number
of variables and the total degree are bounded in terms of `m`. The product of the
open truncated cones in the retained coordinates supplies the open set. Use one domain
per retained dimension and take the maximum over those dimensions and degrees.
-/

@[expose] public section

namespace SigmaModel.Bg

/-- The constant depends only on the number of variables `d`, the degree bound `D`
and the nonempty real open set `U`. `B` is the given bound on the real evaluations. -/
def NormEquiv.Stmt : Prop :=
  ∀ (d D : ℕ) (U : Set (Fin d → ℝ)), IsOpen U → U.Nonempty →
    ∃ C : ℝ, 0 < C ∧ ∀ (p : MvPolynomial (Fin d) ℂ) (B : ℝ),
      p.totalDegree ≤ D → 0 ≤ B →
      (∀ x ∈ U, ‖MvPolynomial.eval (fun j => (x j : ℂ)) p‖ ≤ B) →
      ∀ k, ‖p.coeff k‖ ≤ C * B

end SigmaModel.Bg
