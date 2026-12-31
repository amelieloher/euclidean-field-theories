module

public import SigmaModel.Proofs.Count.Common.Density
public import SigmaModel.Proofs.Obs.Valid.GridStrength
public import SigmaModel.Proofs.Step.Induction.Closed.Step

/-! `CountCommonDensity.Stmt`: the inputs of `CountCommonDensity.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CountCommonDensity.Stmt` without open inputs. -/
theorem CountCommonDensity.proof : CountCommonDensity.Stmt :=
  CountCommonDensity.proof_of
    SigmaModel.Step.proof
    SigmaModel.GridStrength.proof

end SigmaModel
