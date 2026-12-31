module

public import SigmaModel.Proofs.Stiff.JetStep.Main
public import SigmaModel.Proofs.Stiff.MapRegularity.Proof

/-!
# `ReferenceJetStep` without open inputs

P2:L3016–3023. The estimate `CompactFiniteMapRegularity` is imported from its proof.
-/

public section

namespace SigmaModel

/-- The three actual error norms obey the triangular recurrences. -/
theorem ReferenceJetStep.proof : ReferenceJetStep.Stmt :=
  ReferenceJetStep.proof_of CompactFiniteMapRegularity.proof

end SigmaModel
