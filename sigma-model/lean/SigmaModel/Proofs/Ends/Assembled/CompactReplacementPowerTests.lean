module

public import SigmaModel.Statements.Ends.PowerAssembly

/-!
# CompactReplacementPowerTests from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open SigmaModel.Compact SigmaModel.Replace

/-- `CompactReplacementPowerTests` from its parts. -/
theorem CompactReplacementPowerTests.proof_of (hpaths : Bg.TorusPaths.Stmt) :
    CompactReplacementPowerTests.Stmt :=
  compactReplacementPowerTestsAssembly hpaths

end SigmaModel
