module

public import SigmaModel.Proofs.Excess.RealTime.Rectangle
public import SigmaModel.Proofs.Excess.Spectra.Closed.CountTrace

/-! `CountRect.Stmt`: the inputs of `CountRect.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CountRect.Stmt` without open inputs. -/
theorem CountRect.proof : CountRect.Stmt :=
  CountRect.proof_of
    SigmaModel.CountTrace.proof

end SigmaModel
