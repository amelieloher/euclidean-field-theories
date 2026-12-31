module

public import SigmaModel.Proofs.Main.TheoremE
public import SigmaModel.Proofs.Point.SlowTests.Closed.PointSlowTests

/-! `TheoremE.Stmt`: the inputs of `TheoremE.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TheoremE.Stmt` without open inputs. -/
theorem TheoremE.proof : TheoremE.Stmt :=
  TheoremE.proof_of
    SigmaModel.PointSlowTests.proof

end SigmaModel
