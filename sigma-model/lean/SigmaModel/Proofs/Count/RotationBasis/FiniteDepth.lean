module

public import SigmaModel.Statements.Count.FiniteDepth

/-! # CountFiniteDepth (L7094–L7103)

The fixed-depth recurrence is iterated using the checked finite-depth assembly.
-/

public section

namespace SigmaModel

theorem CountFiniteDepth.proof : CountFiniteDepth.Stmt := countFiniteDepth

end SigmaModel
