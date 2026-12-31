module

public import SigmaModel.Statements.Drift.SetupOne

/-!
# RegularSetupOne

Paper L327–364, L2141–2172 and L2635–2678.
Enlarge the common setup constant after fixing the cutoff exponents.
-/

public section

namespace SigmaModel

theorem RegularSetupOne.proof_of (h : RegularSetupExists.Stmt) : RegularSetupOne.Stmt :=
  regularSetupOne h

end SigmaModel
