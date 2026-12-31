module

public import SigmaModel.Proofs.Bg.Laws.Variation.MaximalCoupling
public import SigmaModel.Proofs.Bg.Laws.Wasserstein.CouplingGlue
public import SigmaModel.Proofs.Cal.EntropyJoint.Closed.CalEntropyJoint
public import SigmaModel.Proofs.Cal.TiltProjection.Proof
public import SigmaModel.Proofs.Tilt.Assembled.Closed.TiltDescentMarginal
public import SigmaModel.Proofs.Tilt.Assembled.Closed.TiltPathSum
public import SigmaModel.Proofs.Tilt.Assembled.Closed.TiltReplay
public import SigmaModel.Proofs.Tilt.Assembled.TiltPathBound
public import SigmaModel.Proofs.Tilt.Intermediate.Closed.TiltIntermediate
public import SigmaModel.Proofs.Tilt.LargeComponents.Closed.TiltLargeComponents
public import SigmaModel.Proofs.Tilt.PathCouple.Proof
public import SigmaModel.Proofs.Tilt.Windows.Anchor

/-! `TiltPathBound.Stmt`: the inputs of `TiltPathBound.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TiltPathBound.Stmt` without open inputs. -/
theorem TiltPathBound.proof : TiltPathBound.Stmt :=
  TiltPathBound.proof_of
    SigmaModel.TiltReplay.proof
    SigmaModel.TiltIntermediate.proof
    SigmaModel.TiltPathCouple.proof
    SigmaModel.TiltDescentMarginal.proof
    SigmaModel.TiltLargeComponents.proof
    SigmaModel.TiltPathSum.proof
    SigmaModel.TiltAnchorWindows.proof
    SigmaModel.CalEntropyJoint.proof
    SigmaModel.CalTiltProjection.proof
    SigmaModel.Bg.MaximalCoupling.proof
    SigmaModel.Bg.CouplingGlue.proof

end SigmaModel
