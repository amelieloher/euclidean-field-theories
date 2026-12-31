module

public import SigmaModel.Statements.Count.CommonAssembly
public import SigmaModel.Proofs.Drift.Phi.Grid
public import SigmaModel.Proofs.Drift.Grid.Scales

/-! # CountCommon (L6762–L6945)
Assemble the common kernels, polynomial families, and density prefixes with the
strength comparison, reflection equality, and ordinary drift trajectory.
-/

public section

namespace SigmaModel

theorem CountCommon.proof_of (hKer : CountCommonKernels.Stmt)
    (hFam : CountCommonFamilies.Stmt) (hDens : CountCommonDensity.Stmt)
    (hStr : CountCommonStrength.Stmt) (hMir : CountCommonMirror.Stmt)
    (hRate : DriftRate.Stmt) : CountCommon.Stmt :=
  countCommon hKer hFam hDens hStr hMir hRate DriftNoExit.proof DriftGridComparison.proof
    DriftGridCalculus.proof DriftIntervalDistance.proof

end SigmaModel
