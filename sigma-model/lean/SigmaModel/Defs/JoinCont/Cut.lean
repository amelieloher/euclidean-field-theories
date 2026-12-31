module

public import SigmaModel.Defs.JoinCont.Interior

/-! # C4, P2:L4129–4144
The reciprocal cutoff of an upper-half-space contracted field.
-/

@[expose] public section

namespace SigmaModel

noncomputable section

/-- Reciprocal stereographic coordinate, read away from the south pole. -/
def joinReciprocal (w : Amb 3) : E2 := (1 + w 2)⁻¹ • WithLp.toLp 2 ![w 0, -w 1]

/-- Reflection of the finite chart in its second coordinate. -/
def joinConj (u : E2) : E2 := WithLp.toLp 2 ![u 0, -u 1]

/-- The rational profile with its scalar multiplier and chart argument supplied separately.
Read when the denominator is positive. Specializing to the linear chart gives
`insertionProfile` by definitional equality. -/
def joinChartProfile (a : ℝ) (u : E2) : Amb 3 :=
  let d := ‖u‖ ^ 2 + a ^ 2
  WithLp.toLp 2 ![2 * a * u 0 / d, -2 * a * u 1 / d, (‖u‖ ^ 2 - a ^ 2) / d]

/-- The sum is a single radial multiplier on each of the disjoint disks,
and zero outside their union. -/
def joinCutMultiplier (ψ : ℝ → ℝ) (Q η : ℝ) (roots : Finset E2) (x : E2) : ℝ :=
  ∑ z ∈ roots, ψ (‖x - z‖ / (Q * η))

/-- Reciprocal-coordinate cutoff of the contracted field. The rational formula
at multiplier zero is read only away from the south pole, where its denominator
is positive. Positivity on the entire path is part of JoinContCutTail. -/
def joinCutInterior (ψ : ℝ → ℝ) (v : JoinContField) (r : ℝ) (y : E2)
    (η Q : ℝ) (roots : Finset E2) (t : ℝ) : JoinContField :=
  fun x => if ‖x‖ < r then
    halfSpaceMobius 0 (1 - t + t * joinCutMultiplier ψ Q η roots x)
      (halfSpaceMobius y η (v x))
  else v x

def JoinContRootDisks (v : JoinContField) (r : ℝ) (y : E2)
    (η Q : ℝ) (roots : Finset E2) : Prop :=
  (∀ x, x ∈ roots ↔ x ∈ joinChartDomain v r ∧ joinStereo (v x) = y) ∧
  (∀ z ∈ roots, Metric.closedBall z (3 * Q * η) ⊆ joinChartDomain v r) ∧
  ∀ z ∈ roots, ∀ z' ∈ roots, z ≠ z' →
    Disjoint (Metric.closedBall z (3 * Q * η)) (Metric.closedBall z' (3 * Q * η))

end
end SigmaModel
