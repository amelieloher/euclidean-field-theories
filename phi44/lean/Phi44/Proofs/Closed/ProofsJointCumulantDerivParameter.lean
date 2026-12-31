module

public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.Foundations.Fnd.Cumul.Family
import Phi44.Proofs.S7b.Calc.Parameter
import Phi44.Proofs.S7b.Gibbs.Moments

/-!
# `Phi44.Proofs.jointCumulantDerivParameter`

The conditional proof `Phi44.Proofs.jointCumulantDerivParameter_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.JointCumulant.DerivParameter.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.jointCumulantDerivParameter : Phi44.JointCumulant.DerivParameter.Stmt :=
  Phi44.Proofs.jointCumulantDerivParameter_of
    Phi44.Proofs.jointCumulantHasDerivWithinAtFamily
    Phi44.Proofs.gibbsLawExpMoments

end
