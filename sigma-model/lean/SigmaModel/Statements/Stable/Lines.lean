module

public import SigmaModel.Defs.Stable.Polynomials
public import SigmaModel.Statements.Bg.Complex.Hurwitz
public import SigmaModel.Statements.Bg.Complex.RealRoots

/-!
# Longitudinal lines and the initial deformation

Nodes t.mass.graph/lines (L6406, L6412–L6415) and u.s1415.initial (L6416–L6427).
-/

@[expose] public section

open Filter MvPolynomial Set Topology

namespace SigmaModel

/-- t.mass.graph/lines, L6406 and L6412–L6415, forward implication.
Conjugation of real coefficients applies to every stable polynomial, including
limits with lower degree at L6436 and L6470. No integrals occur. -/
def RotorStableAxis.Stmt : Prop :=
  ∀ (d : ℕ) (V : Type) (p : RotorPoly V d), p.Stable → p.RealAxisRoots

/-- t.mass.graph/lines, L6406 and L6412–L6415, converse. The leading scalar is nonzero.
Use `Bg.Hurwitz.Stmt` for the longitudinal root comparison, and `RotorPoly.HasRotorLeading`
for the fixed nonvanishing top part. No integrals occur. -/
def RotorAxisStable.Stmt : Prop :=
  ∀ (d : ℕ) (V : Type) [Fintype V] (p : RotorPoly V d) (N : V → ℕ),
    p.HasRotorLeading N → p.RealAxisRoots → p.Stable

/-- u.s1415.initial, L6420–L6424. Positive Laguerre roots from `Bg.Laguerre.Stmt`
give real roots of each factor on each longitudinal line. No integrals occur in the claim. -/
def RotorInitialRoots.Stmt : Prop :=
  ∀ (d : ℕ) (V : Type) [Fintype V] (N : V → ℕ), (∀ i, 0 < N i) →
    (rotorProduct (d := d) N).RealAxisRoots

/-- u.s1415.initial, L6426. The directional heat polynomial preserves real roots on
each line by `Bg.RealRoots.Stmt` and `Bg.Hurwitz.Stmt`. No integrals occur. -/
def RotorAxisHeat.Stmt : Prop :=
  ∀ (d : ℕ) (V : Type) [Fintype V] (p : RotorPoly V d) (δ : ℝ), 0 ≤ δ →
    p.RealAxisRoots →
    RotorPoly.RealAxisRoots (rotorExpNeg (δ • rotorAxisDeriv d ^ 2) p : RotorPoly V d)

/-- u.s1415.initial and t.mass.graph/stable, L6418, L6426, L6491. Every deformation
has the same nonzero leading part. Use `Bg.Laguerre.Stmt` and the degree of `rotorPartial`.
No integrals occur. -/
def RotorDeformationLeading.Stmt : Prop :=
  ∀ (d : ℕ) (V : Type) [Fintype V] (g : SpinGraph V) (N : V → ℕ) (δ t : ℝ),
    (∀ i, 0 < N i) → (g.deformation (d := d) N δ t).HasRotorLeading N

end SigmaModel
