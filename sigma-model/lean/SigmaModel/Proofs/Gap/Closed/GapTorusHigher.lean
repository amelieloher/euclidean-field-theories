module

public import SigmaModel.Proofs.Cal.SamplingIncrements.Closed
public import SigmaModel.Proofs.Del.Assembled.Closed.DelRegularRemoval
public import SigmaModel.Proofs.Gap.Assembled.Closed.GapLastHigher
public import SigmaModel.Proofs.Gap.Closed.GapActualResample
public import SigmaModel.Proofs.Gap.Closed.GapChainReadout
public import SigmaModel.Proofs.Gap.Recurrence.Iterate
public import SigmaModel.Proofs.Gap.Recurrence.Normalize
public import SigmaModel.Proofs.Gap.Sums.ScaleSums
public import SigmaModel.Proofs.Gap.Sums.TerminalScale
public import SigmaModel.Proofs.Gap.TorusHigher
public import SigmaModel.Proofs.Grad.LocalFun.Reading

/-! `GapTorusHigher.Stmt`: the inputs of `GapTorusHigher.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapTorusHigher.Stmt` without open inputs. -/
theorem GapTorusHigher.proof : GapTorusHigher.Stmt :=
  GapTorusHigher.proof_of
    SigmaModel.GapChainReadout.proof
    SigmaModel.GapActualResample.proof
    SigmaModel.GapLastHigher.proof
    SigmaModel.CalSamplingIncrements.proof
    SigmaModel.DelRegularRemoval.proof
    SigmaModel.GapScaleSums.proof
    SigmaModel.GapTerminalScale.proof
    SigmaModel.GapNormalizeHigher.proof
    SigmaModel.GapHigherRecurrence.proof
    SigmaModel.GradLocalFunReading.proof

end SigmaModel
