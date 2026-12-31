module

public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.Closed.ProofsHsInverseExistsUnique
import Phi44.Proofs.S7b.Gibbs.Moments
import Phi44.Proofs.S7b.HsBl

/-!
# `Phi44.Proofs.helfferSjostrandCovariance`

The conditional proof `Phi44.Proofs.helfferSjostrandCovariance_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.HelfferSjostrand.Covariance.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.helfferSjostrandCovariance : Phi44.HelfferSjostrand.Covariance.Stmt :=
  Phi44.Proofs.helfferSjostrandCovariance_of
    Phi44.Proofs.hsInverseExistsUnique
    Phi44.Proofs.gibbsLawExpMoments

end
