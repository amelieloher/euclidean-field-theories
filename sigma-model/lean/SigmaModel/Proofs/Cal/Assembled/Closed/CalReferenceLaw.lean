module

public import SigmaModel.Proofs.Cal.Assembled.CalReferenceLaw
public import SigmaModel.Proofs.Cal.ReferenceDraws.Closed.CalReferenceDraws
public import SigmaModel.Proofs.Cal.ReferenceSpine.Proof

/-! `CalReferenceLaw.Stmt`: the inputs of `CalReferenceLaw.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalReferenceLaw.Stmt` without open inputs. -/
theorem CalReferenceLaw.proof : CalReferenceLaw.Stmt :=
  CalReferenceLaw.proof_of
    SigmaModel.CalReferenceDraws.proof
    SigmaModel.CalReferenceSpine.proof

end SigmaModel
