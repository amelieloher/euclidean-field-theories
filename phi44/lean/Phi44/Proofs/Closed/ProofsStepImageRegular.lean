module

public import Phi44.Statements.S7b.AdmissibilityPreserved
import Phi44.Proofs.Closed.ProofsBoundsAtEveryField
import Phi44.Proofs.Closed.ProofsConditionalLawBounds
import Phi44.Proofs.Closed.ProofsMixtureCoercivity
import Phi44.Proofs.Closed.ProofsStepImageDerivatives
import Phi44.Proofs.Foundations.Fnd.Cumul.Basic
import Phi44.Proofs.Foundations.Fnd.Cumul.Split
import Phi44.Proofs.S7b.Reg

/-!
# `Phi44.Proofs.stepImageRegular`

The conditional proof `Phi44.Proofs.stepImageRegular_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.StepImage.Regular.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.stepImageRegular : Phi44.StepImage.Regular.Stmt :=
  Phi44.Proofs.stepImageRegular_of
    Phi44.Proofs.stepImageDerivatives
    Phi44.Proofs.conditionalLawBounds
    Phi44.Proofs.mixtureCoercivity
    Phi44.Proofs.boundsAtEveryField
    Phi44.Proofs.jointCumulantMultilinear
    Phi44.Proofs.partitionCumulantEqZeroOfSplit

end
