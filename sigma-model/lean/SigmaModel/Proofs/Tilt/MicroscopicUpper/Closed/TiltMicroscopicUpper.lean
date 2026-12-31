module

public import SigmaModel.Proofs.Tilt.CumulantDiameter.Proof
public import SigmaModel.Proofs.Tilt.MicroscopicUpper.Main

/-! `TiltMicroscopicUpper.Stmt`: the inputs of `TiltMicroscopicUpper.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TiltMicroscopicUpper.Stmt` without open inputs. -/
theorem TiltMicroscopicUpper.proof : TiltMicroscopicUpper.Stmt :=
  TiltMicroscopicUpper.proof_of
    SigmaModel.TiltCumulantDiameter.proof

end SigmaModel
