module

public import SigmaModel.Statements.Ends.Assembly

/-!
# CompactReplacementChoices from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open SigmaModel.Compact SigmaModel.Replace

/-- `CompactReplacementChoices` from its parts. -/
theorem CompactReplacementChoices.proof_of
    (hmass : CompactMassFill.Stmt) (hordinary : CompactOrdinaryReplace.Stmt) :
    CompactReplacementChoices.Stmt :=
  compactReplacementChoicesAssembly hmass hordinary

end SigmaModel
