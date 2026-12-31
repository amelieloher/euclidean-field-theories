module

public import SigmaModel.Proofs.Replace.Compare.Proof
public import SigmaModel.Proofs.Replace.Growth.Minimum
public import SigmaModel.Proofs.Replace.Integrability.Closed.CompactReplaceHigherIntegrability
public import SigmaModel.Proofs.Replace.Sobolev.Recursion

/-! `CompactReplaceRecursion.Stmt`: the inputs of `CompactReplaceRecursion.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CompactReplaceRecursion.Stmt` without open inputs. -/
theorem CompactReplaceRecursion.proof : CompactReplaceRecursion.Stmt :=
  CompactReplaceRecursion.proof_of
    SigmaModel.CompactReplaceMinimum.proof
    SigmaModel.CompactReplaceCompare.proof
    SigmaModel.CompactReplaceHigherIntegrability.proof

end SigmaModel
