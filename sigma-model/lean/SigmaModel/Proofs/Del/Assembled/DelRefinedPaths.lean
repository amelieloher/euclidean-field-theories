module

public import SigmaModel.Statements.Del.RefinementAssembly

/-!
# DelRefinedPaths from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open Compact Stiff Del MeasureTheory
open scoped ContDiff

/-- `DelRefinedPaths` from its parts. -/
theorem DelRefinedPaths.proof_of (mol : DelRefinementMollification.Stmt)
    (join : DelSampleJoin.Stmt) : DelRefinedPaths.Stmt :=
  delRefinedPaths_of mol join

end SigmaModel
