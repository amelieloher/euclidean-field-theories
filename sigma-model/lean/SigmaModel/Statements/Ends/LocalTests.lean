module

public import SigmaModel.Statements.Bg.Sphere.RotationGroup

/-!
# u.cpt.mark-mass (n=3, P2:L1708, L1750–1753)
The product Haar mass of the rotations close to the prescribed ones.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix.Norms.Elementwise

namespace SigmaModel

/-- P2:L1708, L1750–1753. A ball about each prescribed rotation has uniformly
positive product Haar mass, also for an empty product. Together with the
shortest-rotation coupling of Paper 1 this implements any endpoint candidate.
The observation bump is normalized separately by Haar invariance. -/
def CompactReplacementMarkMass.Stmt : Prop :=
  let G := Matrix.specialOrthogonalGroup (Fin 3) ℝ
  letI : MeasurableSpace G := borel G
  ∀ μ : Measure G, IsProbabilityMeasure μ → μ.IsHaarMeasure →
    ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ a : ℝ, 0 < a ∧
    ∀ (X : Type) [Fintype X], Fintype.card X ≤ k →
    ∀ O : X → G,
      let S : Set (X → G) := {O' | ∀ x, dist (O' x) (O x) < ε}
      MeasurableSet S ∧ ENNReal.ofReal a ≤ (Measure.pi fun _ : X => μ) S

end SigmaModel
