module

public import SigmaModel.Proofs.Step.LowExpansion.LowExpansionParts

/-! LowExpansion from the deterministic expansion parts (L2036–L2066). -/

public section

namespace SigmaModel

theorem LowExpansion.proof : LowExpansion.Stmt :=
  lowExpansion LowExpansionParts.proof

end SigmaModel
