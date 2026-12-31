module

public import Phi44.Statements.S1011.TwoTori
import Phi44.Proofs.Closed.ProofsConsecutiveLevels
import Phi44.Proofs.Closed.ProofsFlowCoefficients
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsOneStepPartA
import Phi44.Proofs.Closed.ProofsOneStepPartB
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.S1011.Tori

/-!
# `Phi44.Proofs.twoToriSameLevels`

The conditional proof `Phi44.Proofs.twoToriSameLevels_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.TwoToriSameLevels.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.twoToriSameLevels : Phi44.TwoToriSameLevels.Stmt :=
  Phi44.Proofs.twoToriSameLevels_of
    Phi44.Proofs.tunedMass
    Phi44.Proofs.oneStepPartA
    Phi44.Proofs.oneStepPartB
    Phi44.Proofs.flowCoefficients
    Phi44.Proofs.consecutiveLevels
    Phi44.Proofs.gaussianReference

end
