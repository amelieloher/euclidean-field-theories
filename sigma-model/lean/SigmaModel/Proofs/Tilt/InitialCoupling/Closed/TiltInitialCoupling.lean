module

public import SigmaModel.Proofs.Cal.Assembled.Closed.CalScalarApprox
public import SigmaModel.Proofs.Cal.ScalarBump.Closed.CalScalarBump
public import SigmaModel.Proofs.Tilt.InitialCoupling.Proof
public import SigmaModel.Proofs.Tilt.MomentTransport.Closed.TiltMomentTransport

/-! `TiltInitialCoupling.Stmt`: the inputs of `TiltInitialCoupling.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TiltInitialCoupling.Stmt` without open inputs. -/
theorem TiltInitialCoupling.proof : TiltInitialCoupling.Stmt :=
  TiltInitialCoupling.proof_of
    SigmaModel.TiltMomentTransport.proof
    SigmaModel.CalScalarApprox.proof
    SigmaModel.CalScalarBump.proof

end SigmaModel
