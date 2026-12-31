module

public import SigmaModel.Proofs.Loc.Chords.Consequences
public import SigmaModel.Statements.Loc.Assembly

/-! Assemble `LocChords` from the weighted estimate and its consequences
(L3027-L3034, L3106-L3108). -/

public section

namespace SigmaModel

theorem LocChords.proof_of (window : LocChordWindow.Stmt) : LocChords.Stmt :=
  locChordsAssembly window LocChordConsequences.proof

end SigmaModel
