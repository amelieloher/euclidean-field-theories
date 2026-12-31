module

public import SigmaModel.Proofs.Cal.SamplingIncrements.Closed
public import SigmaModel.Proofs.Gap.Average.Closed.GapAverage
public import SigmaModel.Proofs.Gap.Parallel.Closed.GapParallel
public import SigmaModel.Proofs.Gap.Resample
public import SigmaModel.Proofs.Gap.Resampling.Closed.GapResample

/-! `GapActualResample.Stmt`: the inputs of `GapActualResample.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapActualResample.Stmt` without open inputs. -/
theorem GapActualResample.proof : GapActualResample.Stmt :=
  GapActualResample.proof_of
    SigmaModel.GapParallel.proof
    SigmaModel.GapAverage.proof
    SigmaModel.CalSamplingIncrements.proof
    SigmaModel.GapResample.proof

end SigmaModel
