module

public import SigmaModel.Statements.Cal.Assembly

/-!
# CalScalarControlled from the statements of its parts

The assembly stands beside the statements.
-/

public section

universe u
namespace SigmaModel

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal
open Compact Stiff Cal

/-- `CalScalarControlled` from its parts. -/
theorem CalScalarControlled.proof_of (ratio : CalRatioBound.Stmt)
    (relative : CalScalarRelative.Stmt) (product : CalScalarProduct.Stmt)
    (scaling : CalScalarScaling.Stmt.{0,0}) : CalScalarControlled.Stmt :=
  calScalarControlled_of ratio relative product scaling

end SigmaModel
