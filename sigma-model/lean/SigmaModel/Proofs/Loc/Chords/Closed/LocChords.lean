module

public import SigmaModel.Proofs.Loc.Chords.Chords
public import SigmaModel.Proofs.Loc.Chords.Closed.LocChordWindow

/-! `LocChords.Stmt`: the inputs of `LocChords.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LocChords.Stmt` without open inputs. -/
theorem LocChords.proof : LocChords.Stmt :=
  LocChords.proof_of
    SigmaModel.LocChordWindow.proof

end SigmaModel
