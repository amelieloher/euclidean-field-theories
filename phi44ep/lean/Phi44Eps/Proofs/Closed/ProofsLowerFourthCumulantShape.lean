module

public import Phi44Eps.Statements.S20.GainStatements
import Phi44Eps.Proofs.Closed.ProofsFixedPointData
import Phi44Eps.Proofs.Closed.ProofsLowerMixedReduction
import Phi44Eps.Proofs.S20.Mixed.Shape

/-!
# `Phi44Eps.Proofs.lowerFourthCumulantShape`

The conditional proof `Phi44Eps.Proofs.lowerFourthCumulantShape_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.LowerFourthCumulantShape.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.lowerFourthCumulantShape : Phi44Eps.LowerFourthCumulantShape.Stmt :=
  Phi44Eps.Proofs.lowerFourthCumulantShape_of
    Phi44Eps.Proofs.lowerMixedReduction
    Phi44Eps.Proofs.fixedPointData

end
