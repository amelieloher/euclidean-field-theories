module

public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.Foundations.Fnd.Cumul.Laplace
import Phi44.Proofs.S7b.Calc.Image
import Phi44.Proofs.S7b.Gibbs.Moments

/-!
# `Phi44.Proofs.stepImageDerivatives`

The conditional proof `Phi44.Proofs.stepImageDerivatives_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.StepImage.Derivatives.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.stepImageDerivatives : Phi44.StepImage.Derivatives.Stmt :=
  Phi44.Proofs.stepImageDerivatives_of
    Phi44.Proofs.logLaplaceCumulant
    Phi44.Proofs.gibbsLawExpMoments

end
