module

public import SigmaModel.Proofs.Drift.SetupExists.Closed.RegularSetupExists
public import SigmaModel.Proofs.Drift.SetupExists.One

/-! `RegularSetupOne.Stmt`: the inputs of `RegularSetupOne.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RegularSetupOne.Stmt` without open inputs. -/
theorem RegularSetupOne.proof : RegularSetupOne.Stmt :=
  RegularSetupOne.proof_of
    SigmaModel.RegularSetupExists.proof

end SigmaModel
