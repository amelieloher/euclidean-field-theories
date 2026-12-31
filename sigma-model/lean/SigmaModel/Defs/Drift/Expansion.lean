module

public import SigmaModel.Statements.Bg.Complex.LaplaceTwo

/-!
# x.s67.expansion, L2204–2212 and L2458–2497

Coefficients are given by a relation at positive inverse coupling. The error
constant in this relation is local to the expansion.
-/

@[expose] public section

open Filter Asymptotics
open scoped Topology

namespace SigmaModel

/-- An expansion through degree two with a logarithmic term. -/
def DriftExpansion (f : ℝ → ℝ) (l c a b : ℝ) : Prop :=
  (fun t => f t - (l * Real.log t + c + a * t + b * t ^ 2)) =O[𝓝[>] 0] fun t => t ^ 3

/-- The subtraction eliminates terms proportional to the area. -/
def driftTwoPeriods (X : ℕ → ℝ) (s : ℕ) : ℝ :=
  4 * X s - X (2 * s)

/-- Inverse coupling multiplier at one step, L2201. -/
def driftCoupling (α ζ t : ℝ) : ℝ :=
  1 + α * t + ζ * t ^ 2

/-- The additive combination of subtracted coefficients in L2492. -/
noncomputable def driftSecondCoefficient (d₀ a b : ℝ) : ℝ :=
  b + a ^ 2 / (2 * d₀)

end SigmaModel
