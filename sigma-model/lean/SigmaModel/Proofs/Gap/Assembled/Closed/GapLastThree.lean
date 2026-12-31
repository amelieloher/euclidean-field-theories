module

public import SigmaModel.Proofs.Del.Assembled.Closed.DelTerminalRemoval
public import SigmaModel.Proofs.Gap.Assembled.GapLastThree
public import SigmaModel.Proofs.Gap.FinalSmooth.Proof
public import SigmaModel.Proofs.Gap.FinalVariance.Proof
public import SigmaModel.Proofs.Gap.ResamplePair.Closed.GapResamplePair
public import SigmaModel.Proofs.Gap.ThreePair.Proof
public import SigmaModel.Proofs.Gap.VertexGeometry.VertexGeometry

/-! `GapLastThree.Stmt`: the inputs of `GapLastThree.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapLastThree.Stmt` without open inputs. -/
theorem GapLastThree.proof : GapLastThree.Stmt :=
  GapLastThree.proof_of
    SigmaModel.GapFinalVariance.proof
    SigmaModel.DelTerminalRemoval.proof
    SigmaModel.GapResamplePair.proof
    SigmaModel.GapThreePair.proof
    SigmaModel.GapVertexGeometry.proof
    SigmaModel.GapFinalSmooth.proof

end SigmaModel
