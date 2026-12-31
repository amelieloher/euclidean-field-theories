module

public import SigmaModel.Proofs.Moves.EndCounts.Terminal
public import SigmaModel.Proofs.Moves.PenaltyJets.Regularity

/-! `CompactTerminalCounts.Stmt`: the inputs of `CompactTerminalCounts.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CompactTerminalCounts.Stmt` without open inputs. -/
theorem CompactTerminalCounts.proof : CompactTerminalCounts.Stmt :=
  CompactTerminalCounts.proof_of
    SigmaModel.CompactPenaltyRegularity.proof

end SigmaModel
