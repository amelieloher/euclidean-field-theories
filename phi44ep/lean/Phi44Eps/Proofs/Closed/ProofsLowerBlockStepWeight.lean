module

public import Phi44Eps.Statements.S20.BlockStatement
import Phi44Eps.Proofs.Closed.ProofsLowerDerivativesCoefficient
import Phi44Eps.Proofs.Closed.ProofsLowerDerivativesCubic
import Phi44Eps.Proofs.Closed.ProofsLowerFluctuation
import Phi44Eps.Proofs.Closed.ProofsLowerGain
import Phi44Eps.Proofs.Closed.ProofsLowerResponse
import Phi44Eps.Proofs.Closed.ProofsLowerTermNorms
import Phi44Eps.Proofs.S20.Step.Weight

/-!
# `Phi44Eps.Proofs.lowerBlockStepWeight`

The conditional proof `Phi44Eps.Proofs.lowerBlockStepWeight_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.LowerBlockStep.partWeight.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.lowerBlockStepWeight : Phi44Eps.LowerBlockStep.partWeight.Stmt :=
  Phi44Eps.Proofs.lowerBlockStepWeight_of
    Phi44Eps.Proofs.lowerFluctuation
    Phi44Eps.Proofs.lowerResponse
    Phi44Eps.Proofs.lowerGain
    Phi44Eps.Proofs.lowerDerivativesCubic
    Phi44Eps.Proofs.lowerDerivativesCoefficient
    Phi44Eps.Proofs.lowerTermNorms

end
