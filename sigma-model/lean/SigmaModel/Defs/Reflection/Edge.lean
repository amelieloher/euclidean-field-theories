module

public import SigmaModel.Defs.Plane
public import SigmaModel.Statements.Bg.Laws.PolyDense

/-!
# x.s1415.masses and u.s1415.edge (L285–L302, L6606–L6616)

The masses and the reflection form are the fixed definitions in `SigmaModel.Defs.Plane`.
The auxiliary root limit is defined before taking any logarithm.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace SigmaModel

/-- A real coordinate polynomial supported on finitely many sites in the positive half-plane. -/
def IsHalfPolynomial {n : ℕ} (F : Config (Site 0 0) n → ℝ) : Prop :=
  ∃ (A : Finset (Site 0 0)) (p : MvPolynomial (A × Fin n) ℝ),
    (∀ x ∈ A, 0 ≤ coordInt x.1) ∧ F = Bg.spinPolynomial A p

/-- L6606 allows a zero rate, before the positive neighbour correlation excludes it. -/
def IsAxialRate {n : ℕ} (μ : Measure (Config (Site 0 0) n)) (ρ : ℝ) : Prop :=
  Tendsto (fun k : ℕ => axialCorr μ (k + 1) ^ (1 / ((k + 1 : ℕ) : ℝ))) atTop (𝓝 ρ)

end SigmaModel
