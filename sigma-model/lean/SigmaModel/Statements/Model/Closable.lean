module

public import SigmaModel.Defs.Gradient
public import SigmaModel.Defs.Plane
public import SigmaModel.Statements.Bg.Laws.CondTower
public import SigmaModel.Statements.Bg.Oper.Spectrum
public import SigmaModel.Statements.Model.Basic

/-!
# u.model.closable

The gradient is closed with dense domain after graph closure (L213–L226, L7400).
Used by the heat and wave arguments, including p.range.heat (L7448–L7462).
The finite laws supply smooth positive densities. In the plane use the inherited
conditional laws and smooth local test forms in the integration by parts.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- The periodic limit inherits the finite Gibbs updates at L7400.
Use b.cond-tower and local cylinder convergence. -/
def PlaneGibbs.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (β : ℝ), 0 < β →
    ∀ (μ : Measure (Config (Site 0 0) n)), IsPlaneLimit β μ → Bg.IsGibbsLaw β μ

/-- The gradient graph is closed and single-valued, with dense domain. Use sphere integration by parts
in the full finite law or in a finite box conditioned on the exterior. Smooth local functions
give the dense domain. -/
def ModelClosable.Stmt : Prop :=
  (ForFiniteSpinLaws fun {_} [_] [_] {_} μ => Bg.Spectrum.IsClosedGraph (gradGraph μ)) ∧
  ∀ (n : ℕ), 3 ≤ n → ∀ (β : ℝ), 0 < β →
    ∀ (μ : Measure (Config (Site 0 0) n)), IsPlaneLimit β μ →
      Bg.Spectrum.IsClosedGraph (gradGraph μ)

end SigmaModel
