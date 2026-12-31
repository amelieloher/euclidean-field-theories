module

public import SigmaModel.Statements.Spin.Setup
public import SigmaModel.Proofs.Drift.SetupExists.Closed.RegularSetupExists

/-!
# SpinSetupExists

The regular tower and stopped run supply the spin setup (L339–L364,
L2141–L2167, L2635–L2678), used in the variance proof at L3652–L3659.
-/

public section

namespace SigmaModel

theorem SpinSetupExists.proof : SpinSetupExists.Stmt :=
  spin_setup_exists RegularSetupExists.proof

end SigmaModel
