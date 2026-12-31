module

public import SigmaModel.Proofs.Cal.Assembled.Closed.CalReferenceLaw
public import SigmaModel.Proofs.Cal.Closed.CalSamplingPieces
public import SigmaModel.Proofs.Gap.Closed.GapChainInitial
public import SigmaModel.Proofs.Gap.Closed.GapChainPrediction
public import SigmaModel.Proofs.Gap.Closed.GapChainProjection
public import SigmaModel.Proofs.Gap.Closed.GapChainResidual
public import SigmaModel.Proofs.Gap.Closed.GapChainReverse
public import SigmaModel.Proofs.Gap.Closed.GapChainScale
public import SigmaModel.Proofs.Gap.Closed.GapChainSetup
public import SigmaModel.Proofs.Gap.Readout

/-! `GapChainReadout.Stmt`: the inputs of `GapChainReadout.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapChainReadout.Stmt` without open inputs. -/
theorem GapChainReadout.proof : GapChainReadout.Stmt :=
  GapChainReadout.proof_of
    SigmaModel.GapChainSetup.proof
    SigmaModel.GapChainPrediction.proof
    SigmaModel.GapChainReverse.proof
    SigmaModel.GapChainResidual.proof
    SigmaModel.GapChainScale.proof
    SigmaModel.GapChainInitial.proof
    SigmaModel.GapChainProjection.proof
    SigmaModel.CalSamplingPieces.proof
    SigmaModel.CalReferenceLaw.proof

end SigmaModel
