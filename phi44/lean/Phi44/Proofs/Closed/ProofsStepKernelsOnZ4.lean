module

public import Phi44.Statements.S8a.StepKernels
import Phi44.Proofs.Closed.ProofsClosedReferenceZ4Limit
import Phi44.Proofs.Closed.ProofsGaussianReferenceOnZ4
import Phi44.Proofs.Foundations.S7.RefZ4
import Phi44.Proofs.S8a.Kernels.Lattice

/-!
# `Phi44.Proofs.stepKernelsOnZ4`

The conditional proof `Phi44.Proofs.stepKernelsOnZ4_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.StepKernels.onZ4.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.stepKernelsOnZ4 : Phi44.StepKernels.onZ4.Stmt :=
  Phi44.Proofs.stepKernelsOnZ4_of
    Phi44.Proofs.gaussianReferenceOnZ4
    Phi44.Proofs.referenceChainOnZ4
    Phi44.Proofs.Closed.referenceZ4Limit

end
