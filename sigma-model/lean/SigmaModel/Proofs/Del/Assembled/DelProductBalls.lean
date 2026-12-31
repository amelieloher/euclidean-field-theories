module

public import SigmaModel.Statements.Del.BallsAssembly

/-!
# DelProductBalls from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open Compact Grad Del Hist MeasureTheory
open scoped ENNReal ContDiff

/-- `DelProductBalls` from its parts. -/
theorem DelProductBalls.proof_of (red : DelSliceReduction.Stmt) (ball₁ : DelSliceBalls.Stmt) :
    DelProductBalls.Stmt :=
  delProductBalls_of red ball₁

end SigmaModel
