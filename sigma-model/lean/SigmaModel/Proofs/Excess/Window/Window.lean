module

public import SigmaModel.Statements.Excess.Assembly
public import SigmaModel.Proofs.Excess.Spectra.CountSpectra

/-! CountWindow, the pressure window at every larger period (L7310–L7318). -/

public section

namespace SigmaModel

theorem CountWindow.proof_of (hrect : CountRect.Stmt) (hbounded : CountBoundedWindow.Stmt) :
    CountWindow.Stmt :=
  countWindow_assembly CountSpectra.proof hrect hbounded

end SigmaModel
