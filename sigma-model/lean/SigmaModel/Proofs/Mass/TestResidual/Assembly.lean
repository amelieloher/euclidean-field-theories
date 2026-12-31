module

public import SigmaModel.Proofs.Mass.TestResidual.Proof
public import SigmaModel.Proofs.Mass.TestScore.Bound

/-! MassTests, the two rotation estimates of L6303–L6306. -/

public section

namespace SigmaModel

theorem MassTests.proof : MassTests.Stmt :=
  ⟨MassTestScoreBound.proof, MassTestResidualBound.proof⟩

end SigmaModel
