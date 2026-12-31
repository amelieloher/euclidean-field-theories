module

public import SigmaModel.Proofs.Tilt.Assembled.TiltPathSum
public import SigmaModel.Proofs.Tilt.DescentRecurrence.Proof
public import SigmaModel.Proofs.Tilt.ExceptionalCount.Proof
public import SigmaModel.Proofs.Tilt.PathBoxes.Main
public import SigmaModel.Proofs.Tilt.PathCount.Proof
public import SigmaModel.Proofs.Tilt.PathExpand.Proof
public import SigmaModel.Proofs.Tilt.PathNumbers.Main
public import SigmaModel.Proofs.Tilt.PathTerm.Closed.TiltPathTerm
public import SigmaModel.Proofs.Tilt.PathTranslates.Main

/-! `TiltPathSum.Stmt`: the inputs of `TiltPathSum.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TiltPathSum.Stmt` without open inputs. -/
theorem TiltPathSum.proof : TiltPathSum.Stmt :=
  TiltPathSum.proof_of
    SigmaModel.TiltDescentRecurrence.proof
    SigmaModel.TiltPathBoxes.proof
    SigmaModel.TiltPathExpand.proof
    SigmaModel.TiltPathCount.proof
    SigmaModel.TiltPathTranslates.proof
    SigmaModel.TiltPathTerm.proof
    SigmaModel.TiltPathNumbers.proof
    SigmaModel.TiltExceptionalCount.proof

end SigmaModel
