module

public import SigmaModel.Proofs.Loc.Bonds.Closed.LocBondTail
public import SigmaModel.Proofs.Loc.Chords.Window
public import SigmaModel.Proofs.Loc.FreeMoment.Closed.LocFreeMoment
public import SigmaModel.Proofs.Loc.Score.Closed.LocChordScore
public import SigmaModel.Proofs.Obs.Trace.Rows

/-! `LocChordWindow.Stmt`: the inputs of `LocChordWindow.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LocChordWindow.Stmt` without open inputs. -/
theorem LocChordWindow.proof : LocChordWindow.Stmt :=
  LocChordWindow.proof_of
    SigmaModel.LocChordScore.proof
    SigmaModel.LocFreeMoment.proof
    SigmaModel.TraceRows.proof
    SigmaModel.LocBondTail.proof

end SigmaModel
