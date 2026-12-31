module

public import Phi44Eps.Statements.S20.GainStatements
import Phi44Eps.Proofs.Closed.ProofsFixedPointData
import Phi44Eps.Proofs.S20.Constants.Main

/-!
# `Phi44Eps.Proofs.lowerConstantsSecond`

The conditional proof `Phi44Eps.Proofs.lowerConstantsSecond_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.LowerConstants.partSecond.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.lowerConstantsSecond : Phi44Eps.LowerConstants.partSecond.Stmt :=
  Phi44Eps.Proofs.lowerConstantsSecond_of
    Phi44Eps.Proofs.fixedPointData

end
