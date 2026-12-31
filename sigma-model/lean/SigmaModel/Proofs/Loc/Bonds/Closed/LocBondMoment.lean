module

public import SigmaModel.Proofs.Loc.Bonds.Moment
public import SigmaModel.Proofs.Loc.Chessboard.Chessboard
public import SigmaModel.Proofs.Loc.History.Marginals
public import SigmaModel.Proofs.Loc.Reflection.Observation
public import SigmaModel.Proofs.Loc.Rough.Moment

/-! `LocBondMoment.Stmt`: the inputs of `LocBondMoment.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LocBondMoment.Stmt` without open inputs. -/
theorem LocBondMoment.proof : LocBondMoment.Stmt :=
  LocBondMoment.proof_of
    SigmaModel.LocRoughMoment.proof
    SigmaModel.LocObservationReflection.proof
    SigmaModel.LocChessboardLaw.proof
    SigmaModel.LocHistoryMarginals.proof

end SigmaModel
