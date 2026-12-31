module

public import SigmaModel.Proofs.Drift.MeanDirection.Proof
public import SigmaModel.Proofs.Drift.MicroscopicDensity.Proof

/-! `DriftMicroscopicDensity.Stmt`: the inputs of `DriftMicroscopicDensity.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `DriftMicroscopicDensity.Stmt` without open inputs. -/
theorem DriftMicroscopicDensity.proof : DriftMicroscopicDensity.Stmt :=
  DriftMicroscopicDensity.proof_of
    SigmaModel.DriftMeanDirection.proof

end SigmaModel
