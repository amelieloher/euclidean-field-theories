module

public import Phi44Eps.Statements.S20.GainStatements
import Phi44Eps.Proofs.Closed.ProofsLowerConstantsFirst
import Phi44Eps.Proofs.Closed.ProofsLowerConstantsSecond
import Phi44Eps.Proofs.Closed.ProofsLowerMixed
import Phi44Eps.Proofs.Closed.ProofsLowerSquare
import Phi44Eps.Proofs.S20.Gain.Main

/-!
# `Phi44Eps.Proofs.lowerGain`

The conditional proof `Phi44Eps.Proofs.lowerGain_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.LowerGain.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.lowerGain : Phi44Eps.LowerGain.Stmt :=
  Phi44Eps.Proofs.lowerGain_of
    Phi44Eps.Proofs.lowerConstantsFirst
    Phi44Eps.Proofs.lowerConstantsSecond
    Phi44Eps.Proofs.lowerSquare
    Phi44Eps.Proofs.lowerMixed

end
