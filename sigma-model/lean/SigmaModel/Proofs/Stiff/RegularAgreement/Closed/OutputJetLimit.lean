module

public import SigmaModel.Proofs.Stiff.RegularAgreement.Locality
public import SigmaModel.Proofs.Stiff.RegularFamily.Main
public import SigmaModel.Proofs.Stiff.RegularOutput.Proof
public import SigmaModel.Proofs.Stiff.WallLimit.Main

/-! `OutputJetLimit.Stmt`: the inputs of `OutputJetLimit.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `OutputJetLimit.Stmt` without open inputs. -/
theorem OutputJetLimit.proof : OutputJetLimit.Stmt :=
  OutputJetLimit.proof_of
    SigmaModel.ConditionalWallLimit.proof
    SigmaModel.RegularOutput.proof
    SigmaModel.RegularFamily.proof

end SigmaModel
