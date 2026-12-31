module

public import SigmaModel.Proofs.Cal.Closed.CalOutputSupport
public import SigmaModel.Proofs.Cal.SamplingIncrements.Closed
public import SigmaModel.Proofs.Gap.Assembled.Closed.GapSeam
public import SigmaModel.Proofs.Gap.Average.Proof
public import SigmaModel.Proofs.Tilt.Assembled.Closed.TiltLocal

/-! `GapAverage.Stmt`: the inputs of `GapAverage.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapAverage.Stmt` without open inputs. -/
theorem GapAverage.proof : GapAverage.Stmt :=
  GapAverage.proof_of
    SigmaModel.TiltLocal.proof
    SigmaModel.CalOutputSupport.proof
    SigmaModel.GapSeam.proof
    SigmaModel.CalSamplingIncrements.proof

end SigmaModel
