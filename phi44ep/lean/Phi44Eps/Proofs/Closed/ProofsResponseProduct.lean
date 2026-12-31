module

public import Phi44Eps.Statements.S1314.GrowthRate
import Phi44Eps.Proofs.Closed.ProofsFixedPointUniquenessFunctional
import Phi44Eps.Proofs.Closed.ProofsFixedPointUniquenessShapes
import Phi44Eps.Proofs.Closed.ProofsLossOfMemory
import Phi44Eps.Proofs.Closed.ProofsResponseAtSources
import Phi44Eps.Proofs.Closed.ProofsSourceFunctionals
import Phi44Eps.Proofs.S1314.GrowthRate.Product

/-!
# `Phi44Eps.Proofs.responseProduct`

The conditional proof `Phi44Eps.Proofs.responseProduct_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.ResponseProduct.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.responseProduct : Phi44Eps.ResponseProduct.Stmt :=
  Phi44Eps.Proofs.responseProduct_of
    Phi44Eps.Proofs.lossOfMemory
    Phi44Eps.Proofs.sourceFunctionals
    Phi44Eps.Proofs.responseAtSources
    Phi44Eps.Proofs.fixedPointUniquenessFunctional
    Phi44Eps.Proofs.fixedPointUniquenessShapes

end
