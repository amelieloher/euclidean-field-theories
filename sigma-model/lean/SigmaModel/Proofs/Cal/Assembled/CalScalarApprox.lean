module

public import SigmaModel.Statements.Cal.Assembly

/-!
# CalScalarApprox from the statements of its parts

The assembly stands beside the statements.
-/

public section

universe u
namespace SigmaModel

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal
open Compact Stiff Cal

/-- `CalScalarApprox` from its parts. -/
theorem CalScalarApprox.proof_of (controlled : CalScalarControlled.Stmt)
    (endBound : CalEndBondBound.Stmt) : CalScalarApprox.Stmt :=
  calScalarApprox_of controlled endBound

end SigmaModel
