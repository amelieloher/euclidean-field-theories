module

public import SigmaModel.Proofs.Stiff.ClusterIncrement.Proof
public import SigmaModel.Proofs.Stiff.GluedFineMatch.Proof

/-! `ClusterIncrement.Stmt`: the inputs of `ClusterIncrement.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ClusterIncrement.Stmt` without open inputs. -/
theorem ClusterIncrement.proof : ClusterIncrement.Stmt :=
  ClusterIncrement.proof_of
    SigmaModel.GluedFineMatch.proof

end SigmaModel
