module

public import SigmaModel.Statements.Del.ReverseBiasAssembly

/-!
# DelReverseBias from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open Compact Hist Stiff Grad Del MeasureTheory

/-- `DelReverseBias` from its parts. -/
theorem DelReverseBias.proof_of (dec : DelReverseDecomposition.Stmt)
    (his : DelReverseHistoryBias.Stmt) (res : DelReverseResidualBias.Stmt) :
    DelReverseBias.Stmt :=
  delReverseBias_of dec his res

end SigmaModel
