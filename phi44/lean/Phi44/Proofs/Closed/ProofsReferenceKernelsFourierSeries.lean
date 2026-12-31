module

public import Phi44.Statements.S8a.ReferenceZ4
import Phi44.Proofs.Closed.ProofsClosedReferenceZ4Limit
import Phi44.Proofs.Closed.ProofsGaussianReferenceOnZ4
import Phi44.Proofs.Closed.ProofsReferenceSymbols
import Phi44.Proofs.S8a.Z4Kernels

/-!
# `Phi44.Proofs.referenceKernelsFourierSeries`

The conditional proof `Phi44.Proofs.referenceKernelsFourierSeries_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.ReferenceKernels.fourierSeries.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.referenceKernelsFourierSeries : Phi44.ReferenceKernels.fourierSeries.Stmt :=
  Phi44.Proofs.referenceKernelsFourierSeries_of
    Phi44.Proofs.Closed.referenceZ4Limit
    Phi44.Proofs.referenceSymbols
    Phi44.Proofs.gaussianReferenceOnZ4

end
