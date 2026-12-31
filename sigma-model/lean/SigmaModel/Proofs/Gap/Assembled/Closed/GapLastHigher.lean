module

public import SigmaModel.Proofs.Del.Assembled.Closed.DelTerminalRemoval
public import SigmaModel.Proofs.Gap.Assembled.GapLastHigher
public import SigmaModel.Proofs.Gap.FinalGradient.Closed.GapFinalGradient
public import SigmaModel.Proofs.Gap.FinalSmooth.Proof
public import SigmaModel.Proofs.Gap.FinalVariance.Proof
public import SigmaModel.Proofs.Gap.ResamplePair.Closed.GapResamplePair
public import SigmaModel.Proofs.Gap.TerminalPath.Proof
public import SigmaModel.Proofs.Gap.VertexGeometry.VertexGeometry

/-! `GapLastHigher.Stmt`: the inputs of `GapLastHigher.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapLastHigher.Stmt` without open inputs. -/
theorem GapLastHigher.proof : GapLastHigher.Stmt :=
  GapLastHigher.proof_of
    SigmaModel.GapFinalVariance.proof
    SigmaModel.DelTerminalRemoval.proof
    SigmaModel.GapResamplePair.proof
    SigmaModel.GapFinalGradient.proof
    SigmaModel.GapTerminalPathEstimate.proof
    SigmaModel.GapVertexGeometry.proof
    SigmaModel.GapFinalSmooth.proof

end SigmaModel
