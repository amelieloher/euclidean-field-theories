module

public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.Foundations.Fnd.Cumul.Basic
import Phi44.Proofs.Foundations.Fnd.Cumul.Family
import Phi44.Proofs.S7b.Calc
import Phi44.Proofs.S7b.Gibbs.Moments

/-!
# `Phi44.Proofs.jointCumulantDerivCoarse`

The conditional proof `Phi44.Proofs.jointCumulantDerivCoarse_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.JointCumulant.DerivCoarse.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.jointCumulantDerivCoarse : Phi44.JointCumulant.DerivCoarse.Stmt :=
  Phi44.Proofs.jointCumulantDerivCoarse_of
    Phi44.Proofs.jointCumulantHasDerivWithinAtFamily
    Phi44.Proofs.jointCumulantReindex
    Phi44.Proofs.gibbsLawExpMoments

end
