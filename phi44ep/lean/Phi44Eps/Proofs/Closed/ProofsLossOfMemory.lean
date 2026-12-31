module

public import Phi44Eps.Statements.S1314.ResponseSources
import Phi44Eps.Proofs.Closed.ProofsLinearEquationLoss
import Phi44Eps.Proofs.S1314.Sources.Memory

/-!
# `Phi44Eps.Proofs.lossOfMemory`

The conditional proof `Phi44Eps.Proofs.lossOfMemory_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.LossOfMemory.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.lossOfMemory : Phi44Eps.LossOfMemory.Stmt :=
  Phi44Eps.Proofs.lossOfMemory_of
    Phi44Eps.Proofs.linearEquationLoss

end
