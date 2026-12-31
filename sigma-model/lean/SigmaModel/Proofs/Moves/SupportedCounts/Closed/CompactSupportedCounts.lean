module

public import SigmaModel.Proofs.Moves.SupportedCounts.Proof
public import SigmaModel.Proofs.Moves.Count.Closed.CompactEnergyMoveCount

/-! `CompactSupportedCounts.Stmt` (P2:L1684–1706, L1720, L1762–1767): the input of
`CompactSupportedCounts.proof_of` is proved. -/

public section

namespace SigmaModel

/-- `CompactSupportedCounts.Stmt` without open inputs. -/
theorem CompactSupportedCounts.proof : CompactSupportedCounts.Stmt :=
  CompactSupportedCounts.proof_of CompactEnergyMoveCount.proof

end SigmaModel
