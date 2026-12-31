module

public import SigmaModel.Proofs.Cal.SamplingIncrements.Closed
public import SigmaModel.Proofs.Cal.SamplingLaw.Proof
public import SigmaModel.Proofs.Gap.SeamIncrement.Proof

/-! `GapSeamIncrement.Stmt`: the inputs of `GapSeamIncrement.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapSeamIncrement.Stmt` without open inputs. -/
theorem GapSeamIncrement.proof : GapSeamIncrement.Stmt :=
  GapSeamIncrement.proof_of
    SigmaModel.CalSamplingIncrements.proof
    SigmaModel.CalSamplingLaw.proof

end SigmaModel
