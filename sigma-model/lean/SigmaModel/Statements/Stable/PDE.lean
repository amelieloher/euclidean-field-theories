module

public import SigmaModel.Defs.Stable.Polynomials

/-!
# The equation satisfied by the polynomial at a collision

Node e.mass.pde, L6447–L6461. These are identities of polynomials, with no integrals.
-/

@[expose] public section

open MvPolynomial

namespace SigmaModel

/-- e.mass.pde, L6447–L6452. `Bg.laguerreFactor` supplies the coefficients of the
site factor. The coordinate derivative is `rotorPartial`. -/
def RotorSiteEquation.Stmt : Prop :=
  ∀ (d : ℕ) (V : Type) [Fintype V] (i : V) (N : ℕ) (a : V × Fin (d + 1) → ℝ),
    0 < N →
    let p := rotorSiteFactor i N (fun j => a (i, j))
    ((2 * N : ℕ) : ℝ) • rotorBondDeriv d i i p =
      rotorEuler a p - ((2 * N : ℕ) : ℝ) • p

/-- e.mass.pde, L6452–L6456. Apply `RotorSiteEquation.Stmt` at the finite centres.
For a nonconstant null affine power, choose a shift pairing to its constant term.
A constant site factor contributes degree zero. -/
def RotorLimitProductEquation.Stmt : Prop :=
  ∀ (d : ℕ) (V : Type) [Fintype V] (N : V → ℕ) (P : RotorPoly V d),
    (∀ i, 0 < N i) → RotorLimitProduct N P →
    ∃ a : V × Fin (d + 1) → ℝ,
      (∑ i, ((2 * N i : ℕ) : ℝ) • rotorBondDeriv d i i) P =
        rotorEuler a P - (P.totalDegree : ℝ) • P

/-- e.mass.pde, L6457–L6461. Conjugate the shifted Euler identity from
`RotorLimitProductEquation.Stmt` by the finite-sum exponential. -/
def RotorPDE.Stmt : Prop :=
  ∀ (d : ℕ) (V : Type) [Fintype V] (g : SpinGraph V) (N : V → ℕ) (δ t : ℝ)
    (P : RotorPoly V d) (a : V × Fin (d + 1) → ℝ),
    (∑ i, ((2 * N i : ℕ) : ℝ) • rotorBondDeriv d i i) P =
      rotorEuler a P - (P.totalDegree : ℝ) • P →
    let F := rotorExpNeg (g.deformationOp d δ t) P
    g.collisionOp d N δ t F = (1 / 2 : ℝ) • (rotorEuler a F - (P.totalDegree : ℝ) • F)

end SigmaModel
