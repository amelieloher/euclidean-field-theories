module

public import Phi44Eps.Statements.S20.DerivativeStatements
import Phi44Eps.Proofs.Closed.ProofsLowerFluctuation
import Phi44Eps.Proofs.Closed.ProofsLowerResponse
import Phi44Eps.Proofs.Closed.ProofsLowerSquareSize
import Phi44Eps.Proofs.S20.Derivatives.Cubic

/-!
# `Phi44Eps.Proofs.lowerDerivativesCubic`

The conditional proof `Phi44Eps.Proofs.lowerDerivativesCubic_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.LowerDerivatives.partCubic.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.lowerDerivativesCubic : Phi44Eps.LowerDerivatives.partCubic.Stmt :=
  Phi44Eps.Proofs.lowerDerivativesCubic_of
    Phi44Eps.Proofs.lowerResponse
    Phi44Eps.Proofs.lowerFluctuation
    Phi44Eps.Proofs.lowerSquareSize

end
