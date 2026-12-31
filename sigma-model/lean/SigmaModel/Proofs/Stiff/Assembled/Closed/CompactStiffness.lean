module

public import SigmaModel.Proofs.Stiff.Assembled.Closed.CompactClockConstruction
public import SigmaModel.Proofs.Stiff.Assembled.CompactStiffness
public import SigmaModel.Proofs.Stiff.ClockExit.ClockExit

/-! `CompactStiffness.Stmt`: the inputs of `CompactStiffness.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CompactStiffness.Stmt` without open inputs. -/
theorem CompactStiffness.proof : CompactStiffness.Stmt :=
  CompactStiffness.proof_of
    SigmaModel.CompactClockExit.proof
    SigmaModel.CompactClockConstruction.proof

end SigmaModel
