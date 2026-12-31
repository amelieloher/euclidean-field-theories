module

public import SigmaModel.Statements.Del.RefinementAssembly

/-!
# DelRefinementMollification from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open Compact Stiff Del MeasureTheory
open scoped ContDiff

/-- `DelRefinementMollification` from its parts. -/
theorem DelRefinementMollification.proof_of (est : DelRefinementEstimates.Stmt)
    (mol : DelSampleMollification.Stmt) : DelRefinementMollification.Stmt :=
  delRefinementMollification_of est mol

end SigmaModel
