module

public import SigmaModel.Proofs.Gap.Assembled.GapSeam
public import SigmaModel.Proofs.Gap.SeamIncrement.Closed.GapSeamIncrement
public import SigmaModel.Proofs.Gap.SquareOscillation.Count
public import SigmaModel.Proofs.Gap.SquareOscillation.Proof

/-! `GapSeam.Stmt`: the inputs of `GapSeam.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapSeam.Stmt` without open inputs. -/
theorem GapSeam.proof : GapSeam.Stmt :=
  GapSeam.proof_of
    SigmaModel.GapSeamIncrement.proof
    SigmaModel.GapSquareOscillation.proof
    SigmaModel.GapSeamCount.proof

end SigmaModel
