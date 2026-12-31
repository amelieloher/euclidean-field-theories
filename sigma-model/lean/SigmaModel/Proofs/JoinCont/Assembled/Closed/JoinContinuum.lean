module

public import SigmaModel.Proofs.JoinCont.Assembled.JoinContinuum
public import SigmaModel.Proofs.JoinCont.DiskBounds.Bounds
public import SigmaModel.Proofs.JoinCont.Port.One.Exterior
public import SigmaModel.Proofs.JoinCont.Port.Three.Paths
public import SigmaModel.Proofs.JoinCont.Port.Two.Closed.JoinContContract
public import SigmaModel.Proofs.JoinCont.Port.Two.Closed.JoinContCrudeJoin
public import SigmaModel.Proofs.JoinCont.Port.Two.Closed.JoinContExteriorStages

/-! `JoinContinuum.Stmt`: the inputs of `JoinContinuum.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `JoinContinuum.Stmt` without open inputs. -/
theorem JoinContinuum.proof : JoinContinuum.Stmt :=
  JoinContinuum.proof_of
    SigmaModel.JoinContHomotopyCalculus.proof
    SigmaModel.JoinContDiskBound.proof
    SigmaModel.JoinContCrudeJoin.proof
    SigmaModel.JoinContExteriorStages.proof
    SigmaModel.JoinContExteriorDensity.proof
    SigmaModel.JoinContContract.proof

end SigmaModel
