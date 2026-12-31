module

public import SigmaModel.Proofs.JoinCont.CompressCollar.Closed.JoinContCompressCollar
public import SigmaModel.Proofs.JoinCont.NormalizeCollar.Proof
public import SigmaModel.Proofs.JoinCont.Port.One.Ring

/-! `JoinContCollarCost.Stmt`: the inputs of `JoinContCollarCost.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `JoinContCollarCost.Stmt` without open inputs. -/
theorem JoinContCollarCost.proof : JoinContCollarCost.Stmt :=
  JoinContCollarCost.proof_of
    SigmaModel.JoinContCompressCollar.proof
    SigmaModel.JoinContNormalizeCollar.proof

end SigmaModel
