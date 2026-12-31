module

public import SigmaModel.Proofs.Excess.Spectra.Closed.CountTrace
public import SigmaModel.Proofs.Excess.Window.Closed.CountWindow
public import SigmaModel.Proofs.Point.TailSpectrum.Spectrum

/-! `PointTailSpectrum.Stmt`: the inputs of `PointTailSpectrum.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PointTailSpectrum.Stmt` without open inputs. -/
theorem PointTailSpectrum.proof : PointTailSpectrum.Stmt :=
  PointTailSpectrum.proof_of
    SigmaModel.CountTrace.proof
    SigmaModel.CountWindow.proof

end SigmaModel
