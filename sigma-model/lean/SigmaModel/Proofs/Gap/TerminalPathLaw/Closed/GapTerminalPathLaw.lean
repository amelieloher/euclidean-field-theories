module

public import SigmaModel.Proofs.Gap.TerminalDensity.Proof
public import SigmaModel.Proofs.Gap.TerminalPathLaw.Proof

/-! `GapTerminalPathLaw.Stmt`: the inputs of `GapTerminalPathLaw.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapTerminalPathLaw.Stmt` without open inputs. -/
theorem GapTerminalPathLaw.proof : GapTerminalPathLaw.Stmt :=
  GapTerminalPathLaw.proof_of
    SigmaModel.GapTerminalDensity.proof

end SigmaModel
