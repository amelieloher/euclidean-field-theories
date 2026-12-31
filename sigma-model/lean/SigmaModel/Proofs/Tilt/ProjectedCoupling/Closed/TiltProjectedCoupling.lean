module

public import SigmaModel.Proofs.Tilt.InitialCoupling.Closed.TiltInitialCoupling
public import SigmaModel.Proofs.Tilt.ProjectedCoupling.Proof

/-! `TiltProjectedCoupling.Stmt`: the inputs of `TiltProjectedCoupling.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TiltProjectedCoupling.Stmt` without open inputs. -/
theorem TiltProjectedCoupling.proof : TiltProjectedCoupling.Stmt :=
  TiltProjectedCoupling.proof_of
    SigmaModel.TiltInitialCoupling.proof

end SigmaModel
