module

public import SigmaModel.Proofs.Tilt.CumulantDiameter.Proof
public import SigmaModel.Proofs.Tilt.CumulantSum.Proof

/-! `TiltCumulantSum.Stmt`: the inputs of `TiltCumulantSum.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TiltCumulantSum.Stmt` without open inputs. -/
theorem TiltCumulantSum.proof : TiltCumulantSum.Stmt :=
  TiltCumulantSum.proof_of
    SigmaModel.TiltCumulantDiameter.proof

end SigmaModel
