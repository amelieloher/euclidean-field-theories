module

public import SigmaModel.Statements.Cal.Assembly

/-!
# CalScalarTail from the statements of its parts

The assembly stands beside the statements.
-/

public section

universe u
namespace SigmaModel

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal
open Compact Stiff Cal

/-- `CalScalarTail` from its parts. -/
theorem CalScalarTail.proof_of (ratio : CalRatioBound.Stmt)
    (relative : CalScalarRelativeTail.Stmt) (product : CalScalarProduct.Stmt)
    (endBound : CalEndBondBound.Stmt) (finish : CalTailFinish.Stmt) : CalScalarTail.Stmt :=
  calScalarTail_of ratio relative product endBound finish

end SigmaModel
