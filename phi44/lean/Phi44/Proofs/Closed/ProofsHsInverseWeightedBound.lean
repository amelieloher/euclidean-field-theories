module

public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.Closed.ProofsHsInverseExistsUnique
import Phi44.Proofs.S7b.Gibbs.Moments
import Phi44.Proofs.S7b.HsWb

/-!
# `Phi44.Proofs.hsInverseWeightedBound`

The conditional proof `Phi44.Proofs.hsInverseWeightedBound_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.HSInverse.WeightedBound.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.hsInverseWeightedBound : Phi44.HSInverse.WeightedBound.Stmt :=
  Phi44.Proofs.hsInverseWeightedBound_of
    Phi44.Proofs.hsInverseExistsUnique
    Phi44.Proofs.gibbsLawExpMoments

end
