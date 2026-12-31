module

public import SigmaModel.Proofs.Cost.FactorTwo.Closed.CostTraceFactorTwo
public import SigmaModel.Proofs.Point.Return.Return

/-! `PointReturn.Stmt`: the inputs of `PointReturn.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PointReturn.Stmt` without open inputs. -/
theorem PointReturn.proof : PointReturn.Stmt :=
  PointReturn.proof_of
    SigmaModel.CostTraceFactorTwo.proof

end SigmaModel
