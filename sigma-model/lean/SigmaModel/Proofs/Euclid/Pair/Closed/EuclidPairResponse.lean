module

public import SigmaModel.Proofs.Euclid.Pair.Response
public import SigmaModel.Proofs.Euclid.VectorHeat.Response

/-! `EuclidPairResponse.Stmt`: the inputs of `EuclidPairResponse.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `EuclidPairResponse.Stmt` without open inputs. -/
theorem EuclidPairResponse.proof : EuclidPairResponse.Stmt :=
  EuclidPairResponse.proof_of
    SigmaModel.EuclidResponseRepresentation.proof

end SigmaModel
