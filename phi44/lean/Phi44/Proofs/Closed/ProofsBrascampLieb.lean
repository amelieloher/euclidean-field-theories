module

public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.Closed.ProofsHelfferSjostrandCovariance
import Phi44.Proofs.Closed.ProofsHsInverseExistsUnique
import Phi44.Proofs.S7b.Gibbs.Moments
import Phi44.Proofs.S7b.HsBl.BrascampLieb

/-!
# `Phi44.Proofs.brascampLieb`

The conditional proof `Phi44.Proofs.brascampLieb_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.BrascampLieb.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.brascampLieb : Phi44.BrascampLieb.Stmt :=
  Phi44.Proofs.brascampLieb_of
    Phi44.Proofs.helfferSjostrandCovariance
    Phi44.Proofs.hsInverseExistsUnique
    Phi44.Proofs.gibbsLawExpMoments

end
