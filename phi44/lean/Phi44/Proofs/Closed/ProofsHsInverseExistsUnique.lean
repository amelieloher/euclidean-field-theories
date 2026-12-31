module

public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S7b.Gibbs.Moments
import Phi44.Proofs.S7b.HsInv

/-!
# `Phi44.Proofs.hsInverseExistsUnique`

The conditional proof `Phi44.Proofs.hsInverseExistsUnique_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.HSInverse.ExistsUnique.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.hsInverseExistsUnique : Phi44.HSInverse.ExistsUnique.Stmt :=
  Phi44.Proofs.hsInverseExistsUnique_of
    Phi44.Proofs.gibbsLawExpMoments

end
