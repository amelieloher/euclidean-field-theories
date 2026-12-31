module

public import SigmaModel.Proofs.Compact.Domain.CoordinateDomain
public import SigmaModel.Proofs.Compact.GridFacts.Partition

/-! `CompactCoordinateDomain.Stmt`: the inputs of `CompactCoordinateDomain.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CompactCoordinateDomain.Stmt` without open inputs. -/
theorem CompactCoordinateDomain.proof : CompactCoordinateDomain.Stmt :=
  CompactCoordinateDomain.proof_of
    SigmaModel.CompactGridPartition.proof

end SigmaModel
