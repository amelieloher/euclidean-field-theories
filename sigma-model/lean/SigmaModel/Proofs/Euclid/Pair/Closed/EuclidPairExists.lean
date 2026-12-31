module

public import SigmaModel.Proofs.Euclid.Heat.Invariant
public import SigmaModel.Proofs.Euclid.Pair.Exists

/-! `EuclidPairExists.Stmt`: the inputs of `EuclidPairExists.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `EuclidPairExists.Stmt` without open inputs. -/
theorem EuclidPairExists.proof : EuclidPairExists.Stmt :=
  EuclidPairExists.proof_of
    SigmaModel.EuclidFlowInvariant.proof

end SigmaModel
