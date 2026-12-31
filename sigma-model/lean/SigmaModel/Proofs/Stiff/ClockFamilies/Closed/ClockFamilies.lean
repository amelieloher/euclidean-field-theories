module

public import SigmaModel.Proofs.Stiff.ClockFamilies.Proof
public import SigmaModel.Proofs.Moves.ObservationSelectors.Proof

/-! `ClockFamilies.Stmt` (P2:L1508–1536, L1651–1684, L1769): the input of
`ClockFamilies.proof_of` is proved. -/

public section

namespace SigmaModel

/-- `ClockFamilies.Stmt` without open inputs. -/
theorem ClockFamilies.proof : ClockFamilies.Stmt :=
  ClockFamilies.proof_of CompactObservationSelectors.proof

end SigmaModel
