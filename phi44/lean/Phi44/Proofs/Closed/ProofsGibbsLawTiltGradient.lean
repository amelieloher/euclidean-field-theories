module

public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.Closed.ProofsHelfferSjostrandCovariance
import Phi44.Proofs.Foundations.Fnd.Cumul.Family
import Phi44.Proofs.S7b.Gibbs
import Phi44.Proofs.S7b.Gibbs.Moments
import Phi44.Proofs.S7b.Grad.Tilt

/-!
# `Phi44.Proofs.gibbsLawTiltGradient`

The conditional proof `Phi44.Proofs.gibbsLawTiltGradient_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.GibbsLaw.TiltGradient.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.gibbsLawTiltGradient : Phi44.GibbsLaw.TiltGradient.Stmt :=
  Phi44.Proofs.gibbsLawTiltGradient_of
    Phi44.Proofs.jointCumulantHasDerivWithinAtFamily
    Phi44.Proofs.helfferSjostrandCovariance
    Phi44.Proofs.hsInverseOfClassical
    Phi44.Proofs.gibbsLawExpMoments

end
