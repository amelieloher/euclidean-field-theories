module

public import SigmaModel.Proofs.Excess.Slope.Closed.CountInitialWidth
public import SigmaModel.Proofs.Excess.Spectra.CountTrace

/-! `CountTrace.Stmt`: the inputs of `CountTrace.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CountTrace.Stmt` without open inputs. -/
theorem CountTrace.proof : CountTrace.Stmt :=
  CountTrace.proof_of
    SigmaModel.CountInitialWidth.proof

end SigmaModel
