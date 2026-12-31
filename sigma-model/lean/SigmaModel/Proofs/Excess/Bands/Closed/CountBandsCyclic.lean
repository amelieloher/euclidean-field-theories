module

public import SigmaModel.Proofs.Excess.Bands.CountBandsCyclic
public import SigmaModel.Proofs.Excess.RealTime.Closed.CountRect

/-! `CountBandsCyclic.Stmt`: the inputs of `CountBandsCyclic.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CountBandsCyclic.Stmt` without open inputs. -/
theorem CountBandsCyclic.proof : CountBandsCyclic.Stmt :=
  CountBandsCyclic.proof_of
    SigmaModel.CountRect.proof

end SigmaModel
