module

public import Phi44Eps.Statements.S20.GainStatements
import Phi44Eps.Proofs.Closed.ProofsFixedPointData
import Phi44Eps.Proofs.Closed.ProofsLowerMixedReduction
import Phi44Eps.Proofs.S20.Mixed.Main

/-!
# `Phi44Eps.Proofs.lowerMixed`

The conditional proof `Phi44Eps.Proofs.lowerMixed_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.LowerMixed.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.lowerMixed : Phi44Eps.LowerMixed.Stmt :=
  Phi44Eps.Proofs.lowerMixed_of
    Phi44Eps.Proofs.lowerMixedReduction
    Phi44Eps.Proofs.fixedPointData

end
