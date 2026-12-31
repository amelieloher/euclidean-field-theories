module

public import Phi44Eps.Statements.S9.LinearEquation
import Phi44Eps.Proofs.S9.LinearEquation.Main
import Phi44Eps.Proofs.S9.Transfer.JetIntegral
import Phi44Eps.Proofs.S9.Transfer.TwoLaw

/-!
# `Phi44Eps.Proofs.linearEquationTwoLaws`

The conditional proof `Phi44Eps.Proofs.linearEquationTwoLaws_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.LinearEquation.partTwoLaws.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.linearEquationTwoLaws : Phi44Eps.LinearEquation.partTwoLaws.Stmt :=
  Phi44Eps.Proofs.linearEquationTwoLaws_of
    Phi44Eps.Proofs.sourceTransferTwoLaws
    Phi44Eps.Proofs.jetSeriesIntegral

end
