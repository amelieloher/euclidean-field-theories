module

public import SigmaModel.Proofs.Del.Finiteness
public import SigmaModel.Proofs.Del.TiltCovariance.Omission
public import SigmaModel.Proofs.Gap.Finiteness

/-! `GapDiskFiniteness.Stmt`: the inputs of `GapDiskFiniteness.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapDiskFiniteness.Stmt` without open inputs. -/
theorem GapDiskFiniteness.proof : GapDiskFiniteness.Stmt :=
  GapDiskFiniteness.proof_of
    SigmaModel.DelOmissionL2.proof
    SigmaModel.DelDiskL2.proof

end SigmaModel
