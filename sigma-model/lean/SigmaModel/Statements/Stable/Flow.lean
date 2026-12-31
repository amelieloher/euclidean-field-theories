module

public import SigmaModel.Statements.Stable.Lines
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The regularized deformation and stable approximants

Node t.mass.graph/stable, L6400–L6401 and L6409–L6492.
-/

@[expose] public section

open Filter MvPolynomial Set Topology

namespace SigmaModel

/-- t.mass.graph/stable, L6426 and L6491. Continuous parameter dependence of the
bounded-degree polynomial, followed by `Bg.HurwitzTube.Stmt` and
`RotorDeformationLeading.Stmt`, gives closedness and allows removal of the regulator.
No integrals occur. -/
def RotorDeformationContinuous.Stmt : Prop :=
  ∀ (d : ℕ) (V : Type) [Fintype V] (g : SpinGraph V) (N : V → ℕ) (p : ℝ × ℝ),
    TendstoLocallyUniformly
      (fun (s : ℝ × ℝ) (z : V × Fin (d + 1) → ℂ) => aeval z (g.deformation (d := d) N s.1 s.2))
      (fun z => aeval z (g.deformation (d := d) N p.1 p.2)) (𝓝 p)

/-- t.mass.graph/stable, L6401 and L6491. Every summand uses an even-order
differential operator on the globally even `rotorProduct`. No integrals occur. -/
def RotorDeformationEven.Stmt : Prop :=
  ∀ (d : ℕ) (V : Type) [Fintype V] (g : SpinGraph V) (N : V → ℕ) (δ t : ℝ)
    (z : V × Fin (d + 1) → ℂ),
    aeval (-z) (g.deformation N δ t) = aeval z (g.deformation N δ t)

/-- t.mass.graph/stable, L6400–L6401, L6409–L6492. Use `RotorInitialRoots.Stmt`,
the deformation and line statements, `RotorCollision.Stmt`, `RotorPDE.Stmt` and the
cone contradiction. The bound includes equality, and N is strictly positive at every
site. No integrals occur. -/
def RotorPolynomialStability.Stmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (V : Type) [Fintype V] [DecidableEq V] (g : SpinGraph V),
    g.Ferromagnetic → ∀ N : V → ℕ, (∀ i, 0 < N i) →
    (∀ i, g.incidentWeight i / 2 ≤ (N i : ℝ)) →
    (g.deformation (d := d) N 0 1).Stable ∧
    ∀ z : V × Fin (d + 1) → ℂ,
      aeval (-z) (g.deformation N 0 1) = aeval z (g.deformation N 0 1)

end SigmaModel
