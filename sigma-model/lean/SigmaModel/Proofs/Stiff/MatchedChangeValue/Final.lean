module

public import SigmaModel.Proofs.Stiff.MatchedChangeValue.Proof
public import SigmaModel.Proofs.Stiff.DiskFieldMatch.Proof
public import SigmaModel.Proofs.Stiff.GluedFineMatch.Proof
public import SigmaModel.Proofs.Stiff.ClusterIncrement.Proof

/-!
# `MatchedChangeValue` with its inputs (Paper 2, P2:L2829–2841)

`MatchedChangeValue.proof_of` with `DiskFieldMatch`, and `ClusterIncrement` from
`GluedFineMatch`.
-/

public section

namespace SigmaModel

/-- The first half of `MatchedChangeField`: the changed set and the values. -/
theorem MatchedChangeValue.proof : MatchedChangeValue.Stmt :=
  MatchedChangeValue.proof_of DiskFieldMatch.proof
    (ClusterIncrement.proof_of GluedFineMatch.proof)

end SigmaModel
