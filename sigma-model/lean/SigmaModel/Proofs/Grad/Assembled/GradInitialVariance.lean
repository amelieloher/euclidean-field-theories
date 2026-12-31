module

public import SigmaModel.Statements.Grad.InitialAssembly

/-!
# GradInitialVariance from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory
open SigmaModel.Compact SigmaModel.Grad SigmaModel.Hist
open scoped ContDiff ENNReal

/-- `GradInitialVariance` from its parts. -/
theorem GradInitialVariance.proof_of (ker : HistoryInitialKernel.Stmt)
    (joint : HistoryJointLaw.Stmt) (norm : HistoryNormalisation.Stmt)
    (ex : HistoryInverseExists.Stmt) (en : HistoryInverseEnergy.Stmt)
    (rem : GradInitialRemoval.Stmt) : GradInitialVariance.Stmt :=
  gradInitialVariance_of ker joint norm ex en rem

end SigmaModel
