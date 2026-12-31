module

public import SigmaModel.Proofs.Count.Common.Closed.CountCommonDensity
public import SigmaModel.Proofs.Count.Common.Closed.CountCommonFamilies
public import SigmaModel.Proofs.Count.Common.Closed.CountCommonKernels
public import SigmaModel.Proofs.Count.Common.Common
public import SigmaModel.Proofs.Count.Mirror.Main
public import SigmaModel.Proofs.Count.Strength.Main
public import SigmaModel.Proofs.Drift.Rate.Closed.DriftRate

/-! `CountCommon.Stmt`: the inputs of `CountCommon.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CountCommon.Stmt` without open inputs. -/
theorem CountCommon.proof : CountCommon.Stmt :=
  CountCommon.proof_of
    SigmaModel.CountCommonKernels.proof
    SigmaModel.CountCommonFamilies.proof
    SigmaModel.CountCommonDensity.proof
    SigmaModel.CountCommonStrength.proof
    SigmaModel.CountCommonMirror.proof
    SigmaModel.DriftRate.proof

end SigmaModel
