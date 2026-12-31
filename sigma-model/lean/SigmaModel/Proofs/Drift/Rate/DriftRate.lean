module

public import SigmaModel.Statements.Drift.RateAssembly
public import SigmaModel.Proofs.Drift.Coefficients.Coefficients
public import SigmaModel.Proofs.Drift.Expansion.Expansion
public import SigmaModel.Proofs.Drift.Expansion.PeriodRecursion
public import SigmaModel.Proofs.Drift.Expansion.ScaleSums
public import SigmaModel.Proofs.Drift.Finite.LevelZero
public import SigmaModel.Proofs.Drift.Finite.PartitionCoeffBounds
public import SigmaModel.Proofs.Drift.MicroscopicDensity.Closed.DriftMicroscopicDensity
public import SigmaModel.Proofs.Drift.Slopes.Microscopic
public import SigmaModel.Proofs.Drift.TorusIntegrals.TorusIntegrals

/-!
# DriftRate, L2447–L2627

The finite-period scale sums and microscopic slopes identify the two limits.
The contraction along the formal tower supplies the geometric rate.
-/

public section

namespace SigmaModel

theorem DriftRate.proof_of
    (hMap : DriftFormalMap.Stmt) (hCon : DriftMapContraction.Stmt)
    (hFin : DriftFinite.Stmt) : DriftRate.Stmt :=
  assembleDriftRate hMap hCon hFin DriftTorusIntegrals.proof DriftPartitionCoeffBounds.proof
    DriftPeriodRecursion.proof DriftScaleSums.proof DriftMicroscopicDensity.proof
    DriftExpansion.proof DriftLevelZero.proof DriftMicroscopicSlopes.proof DriftCoefficients.proof

end SigmaModel
