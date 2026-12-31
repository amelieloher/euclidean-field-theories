module

public import SigmaModel.Proofs.Point.SlowTests.Proof
public import SigmaModel.Proofs.Point.Tests.Closed.RangeTests

/-! `PointSlowTests.Stmt`: the inputs of `PointSlowTests.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PointSlowTests.Stmt` without open inputs. -/
theorem PointSlowTests.proof : PointSlowTests.Stmt :=
  PointSlowTests.proof_of
    SigmaModel.RangeTests.proof

end SigmaModel
