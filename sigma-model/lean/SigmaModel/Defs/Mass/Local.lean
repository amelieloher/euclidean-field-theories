module

public import SigmaModel.Defs.Mass.Angles
public import SigmaModel.Defs.FormCalc.Box

/-!
# l.mass.local and t.mass.angles (L6243–L6269, L6288–L6294)

The stiffness condition is the existing grid's remaining-stiffness relation.
The corrected statement attaches the common lower side bound to both alternatives.
-/

@[expose] public section

namespace SigmaModel

/-- The whole stiffness sequence is on the grid, including its last level. -/
def MassGridData (n L : ℕ) (H β : ℝ) (B : ℕ → ℝ) (j : ℕ) : Prop :=
  H ≤ β ∧ j ≤ gridTop n L H β ∧
    ∀ i ≤ gridTop n L H β, IsRemaining n β ((L : ℝ) ^ i) (B i)

/-- Either a full weak side or a pressure-window side, in both cases at least
`a * rBeta n β` and at least three. -/
def MassAdmittedSide (n L mStar : ℕ) (H a C₀ β : ℝ) (R : ℕ) : Prop :=
  3 ≤ R ∧ a * rBeta n β ≤ R ∧
    (IsFullWeakPeriod n L mStar H β R ∨
      ∃ p : ℝ, IsPressure n β p ∧ MassPressureWindow n β p C₀ R)

/-- Longitudinal displacement of the two cells, reduced after forming the offset. -/
def massAngleLong {R : ℕ} (ℓ m : ℕ) : Site R R := ((m * ℓ : ℕ), 0)

/-- Translate in the transverse coordinate by twice the indicated side. -/
def massAngleAcross {R : ℕ} (s : ℕ) : Site R R := (0, (2 * s : ℕ))

/-- The two squares of a chord observable. -/
def massAngleSupport {R : ℕ} (a v : Site R R) (ℓ : ℕ) : Finset (Site R R) :=
  square a ℓ ∪ square (a + v) ℓ

end SigmaModel
