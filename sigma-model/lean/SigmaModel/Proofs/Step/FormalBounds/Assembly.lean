module

public import SigmaModel.Proofs.Step.FormalBounds.Parts

/-! The `FormalBounds` assembly from the three estimates (L1943, L1962–L1963, L2050–L2060). -/

public section

namespace SigmaModel

theorem FormalBounds.proof_of (h : FormalBoundsParts.Stmt) : FormalBounds.Stmt :=
  formalBounds h

theorem FormalBounds.proof : FormalBounds.Stmt :=
  formalBounds FormalBoundsParts.proof

end SigmaModel
