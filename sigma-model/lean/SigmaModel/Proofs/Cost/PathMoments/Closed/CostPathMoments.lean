module

public import SigmaModel.Proofs.Cost.AngleChord.Closed.CostAngleChord
public import SigmaModel.Proofs.Cost.AngleTensor.Closed.CostAngleTensor
public import SigmaModel.Proofs.Cost.PathMoments.Proof

/-! `CostPathMoments.Stmt`: the inputs of `CostPathMoments.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CostPathMoments.Stmt` without open inputs. -/
theorem CostPathMoments.proof : CostPathMoments.Stmt :=
  CostPathMoments.proof_of
    SigmaModel.CostAngleChord.proof
    SigmaModel.CostAngleTensor.proof

end SigmaModel
