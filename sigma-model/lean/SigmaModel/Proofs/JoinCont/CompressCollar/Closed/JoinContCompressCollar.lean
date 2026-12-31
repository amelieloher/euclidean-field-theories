module

public import SigmaModel.Proofs.JoinCont.CompressCollar.Proof
public import SigmaModel.Proofs.JoinCont.PolarCircle.PolarEnergy
public import SigmaModel.Proofs.JoinCont.RadialMap.Proof

/-! `JoinContCompressCollar.Stmt`: the inputs of `JoinContCompressCollar.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `JoinContCompressCollar.Stmt` without open inputs. -/
theorem JoinContCompressCollar.proof : JoinContCompressCollar.Stmt :=
  JoinContCompressCollar.proof_of
    SigmaModel.JoinContRadialMap.proof
    SigmaModel.JoinContPolarEnergy.proof

end SigmaModel
