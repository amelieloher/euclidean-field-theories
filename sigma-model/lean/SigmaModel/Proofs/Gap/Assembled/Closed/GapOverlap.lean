module

public import SigmaModel.Proofs.Gap.AheadEnds.AheadEnds
public import SigmaModel.Proofs.Gap.Assembled.Closed.GapOverlapTrial
public import SigmaModel.Proofs.Gap.Assembled.GapOverlap
public import SigmaModel.Proofs.Gap.TrialRecursion.Proof

/-! `GapOverlap.Stmt`: the inputs of `GapOverlap.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapOverlap.Stmt` without open inputs. -/
theorem GapOverlap.proof : GapOverlap.Stmt :=
  GapOverlap.proof_of
    SigmaModel.GapOverlapTrial.proof
    SigmaModel.GapTrialRecursion.proof
    SigmaModel.GapAheadEnds.proof

end SigmaModel
