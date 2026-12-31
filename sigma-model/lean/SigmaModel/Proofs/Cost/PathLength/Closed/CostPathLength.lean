module

public import SigmaModel.Proofs.Cost.AngleChord.Closed.CostAngleChord
public import SigmaModel.Proofs.Cost.AngleTensor.Closed.CostAngleTensor
public import SigmaModel.Proofs.Cost.PathLength.Proof
public import SigmaModel.Proofs.Cost.PathMoments.Closed.CostPathMoments

/-! `CostPathLength.Stmt`: the inputs of `CostPathLength.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CostPathLength.Stmt` without open inputs. -/
theorem CostPathLength.proof : CostPathLength.Stmt :=
  CostPathLength.proof_of
    SigmaModel.CostPathMoments.proof
    SigmaModel.CostAngleChord.proof
    SigmaModel.CostAngleTensor.proof

end SigmaModel
