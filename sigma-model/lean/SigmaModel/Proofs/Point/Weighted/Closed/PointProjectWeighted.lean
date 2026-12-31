module

public import SigmaModel.Proofs.FormCalc.NormDual.Proof
public import SigmaModel.Proofs.Point.Weighted.Proof

/-! `PointProjectWeighted.Stmt`: the inputs of `PointProjectWeighted.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PointProjectWeighted.Stmt` without open inputs. -/
theorem PointProjectWeighted.proof : PointProjectWeighted.Stmt :=
  PointProjectWeighted.proof_of
    SigmaModel.FormCalc.NormDual.proof

end SigmaModel
