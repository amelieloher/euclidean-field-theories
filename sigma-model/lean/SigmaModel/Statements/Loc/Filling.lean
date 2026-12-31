module

public import SigmaModel.Defs.Loc.Geometry

/-! l.loc.fill (statement L2819-L2825, proof L2827-L2853). -/

@[expose] public section

namespace SigmaModel

/-- Extend the map of one square boundary, with sup-metric on the square (L2842-L2852).
`Bg.SpherePacking.Stmt` gives a pole away from the antipodal image of the boundary.
The radial interpolation stays away from zero and can be normalized. -/
def LocSquareFill.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ A : NNReal, ∃ C : NNReal,
    let B := {z : Fin 2 → ℝ // ‖z‖ = 1}
    ∀ f : B → Sph n, LipschitzWith A f →
    ∃ g : (Fin 2 → ℝ) → Sph n,
      LipschitzOnWith C g (Metric.closedBall 0 1) ∧ ∀ z : B, g z = f z

/-- Strict feasibility for each exterior boundary. Use `Bg.McShane.Stmt` in each Euclidean
coordinate and `LocSquareFill.Stmt` in the cells disjoint from the boundary. The radius
condition permits both subdivisions, including on wrapped rectangles. -/
def LocFillFeasible.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (v w : ℕ) [NeZero v] [NeZero w],
    3 ≤ v → 3 ≤ w → ∀ ε u : ℝ, 0 < ε → ε ≤ ε₀ → 0 < u →
    1 ≤ (min v w : ℝ) * ε * u → ∀ A : Finset (Site v w),
    let T := Periods.square v w
    ∀ q : Config (Site v w) n, (∀ x ∈ T.locBoundary A, ∀ y ∈ T.locBoundary A,
        ‖(q x : Amb n) - q y‖ ≤ ε * u * T.graphDist x y) →
      ∃ q', T.IsShortFilling A u q q'

/-- A single measurable filling rule serves all boundary data. The filled coordinates depend
only on the exterior boundary. The strict output inequalities allow a measurable choice from a
fixed countable dense set of fillings. The Euclidean extension and sphere packing at L2830-L2852
apply in each direction using its own subdivision. The empty boundary is included. -/
def LocFill.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (v w : ℕ) [NeZero v] [NeZero w],
    3 ≤ v → 3 ≤ w → ∀ (ε u : ℝ), 0 < ε → ε ≤ ε₀ → 0 < u →
    1 ≤ (min v w : ℝ) * ε * u → ∀ A : Finset (Site v w),
    let T := Periods.square v w
    ∃ fill : Config (Site v w) n → Config (Site v w) n,
      Measurable fill ∧
      (∀ x ∈ A, DependsOn (fun q => fill q x) (T.locBoundary A)) ∧
      ∀ q, (∀ x ∈ T.locBoundary A, ∀ y ∈ T.locBoundary A,
        ‖(q x : Amb n) - q y‖ ≤ ε * u * T.graphDist x y) →
        T.IsShortFilling A u q (fill q)

end SigmaModel
