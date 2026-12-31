module

public import SigmaModel.Statements.Cal.ProductSteps

/-!
# CalScalarProduct from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open Compact Stiff Cal

/-- `CalScalarProduct` from its parts. -/
theorem CalScalarProduct.proof_of (lag : CalProductLag.Stmt) (deep : CalDeepNorm.Stmt)
    (mean : CalMeanNorm.Stmt) : CalScalarProduct.Stmt :=
  calScalarProduct_of lag deep mean

end SigmaModel
