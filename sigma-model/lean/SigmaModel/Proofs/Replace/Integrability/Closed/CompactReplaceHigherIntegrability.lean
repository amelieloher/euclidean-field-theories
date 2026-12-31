module

public import SigmaModel.Proofs.Replace.Caccioppoli.Proof
public import SigmaModel.Proofs.Replace.Integrability.HigherIntegrability

/-! `CompactReplaceHigherIntegrability.Stmt`: the inputs of `CompactReplaceHigherIntegrability.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CompactReplaceHigherIntegrability.Stmt` without open inputs. -/
theorem CompactReplaceHigherIntegrability.proof : CompactReplaceHigherIntegrability.Stmt :=
  CompactReplaceHigherIntegrability.proof_of
    SigmaModel.CompactReplaceCaccioppoli.proof

end SigmaModel
