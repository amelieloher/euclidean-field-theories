module

public import SigmaModel.Proofs.Excess.Bands.Closed.CountBandsCyclic
public import SigmaModel.Proofs.Excess.LocalBands.CountBandsLocal
public import SigmaModel.Proofs.Excess.Sides.Closed.CountSides

/-! `CountBandsLocal.Stmt`: the inputs of `CountBandsLocal.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CountBandsLocal.Stmt` without open inputs. -/
theorem CountBandsLocal.proof : CountBandsLocal.Stmt :=
  CountBandsLocal.proof_of
    SigmaModel.CountBandsCyclic.proof
    SigmaModel.CountSides.proof

end SigmaModel
