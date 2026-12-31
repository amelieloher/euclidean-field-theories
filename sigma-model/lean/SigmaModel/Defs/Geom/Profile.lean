module

public import SigmaModel.Defs.Dynamics

/-!
# b.del.profile, P2:L3898–3906, L3960–3990, L4039–4049, L4508–4514

The reciprocal coordinate is written without a division by the spatial coordinate.
The cutoff radius is independent of scale, including when the microscopic sphere grows
from zero at a face. For a continuum profile the radius is D times the scale.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace SigmaModel

noncomputable section

/-- North pole at infinity, with reciprocal coordinate
`t * ψ (‖x‖ / R) / (A x)` in complex coordinates. The value at the origin
is defined by the rational expression when t is positive. -/
def insertionProfile (ψ : ℝ → ℝ) (R t : ℝ) (A : E2 ≃L[ℝ] E2) (x : E2) : Amb 3 :=
  let u := A x
  let a := t * ψ (‖x‖ / R)
  let d := ‖u‖ ^ 2 + a ^ 2
  WithLp.toLp 2 ![2 * a * u 0 / d, -2 * a * u 1 / d, (‖u‖ ^ 2 - a ^ 2) / d]

/-- Continuum half Dirichlet energy density, using the two coordinate derivatives. -/
def insertionEnergyDensity (q : E2 → Amb 3) (x : E2) : ℝ :=
  (∑ i : Fin 2, ‖fderiv ℝ q x (EuclideanSpace.single i 1)‖ ^ 2) / 2

/-- Half Dirichlet energy on the plane. Read only for integrable energy density. -/
def insertionEnergy (q : E2 → Amb 3) : ℝ :=
  ∫ x, insertionEnergyDensity q x

/-- The fixed radial cutoff from P2:L3898. -/
def InsertionCutoff (ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ (∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) ∧
    (∀ u ≤ 1, ψ u = 1) ∧ (∀ u ≥ 2, ψ u = 0)

/-- The lifted sites around a face, in the two Euclidean coordinates. -/
def faceSite (x : ℤ × ℤ) : E2 :=
  WithLp.toLp 2 ![(x.1 : ℝ) + 1 / 2, (x.2 : ℝ) + 1 / 2]

end
end SigmaModel
