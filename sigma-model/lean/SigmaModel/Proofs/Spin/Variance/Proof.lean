module

public import SigmaModel.Statements.Spin.VarianceAssembly
public import SigmaModel.Proofs.Spin.Variance.Setup
public import SigmaModel.Proofs.Loc.PrefixExtension.Margin
public import SigmaModel.Proofs.Spin.VarianceImages.Proof
public import SigmaModel.Proofs.Spin.SameAncestor.CommonRows
public import SigmaModel.Proofs.Spin.Planar.Decomposition
public import SigmaModel.Proofs.Spin.Planar.Remainder
public import SigmaModel.Proofs.Obs.Trace.Rows
public import SigmaModel.Proofs.Obs.Covariance.Covariance
public import SigmaModel.Proofs.Bg.Laws.Tower.Rotation

/-!
# SpinVariance

Theorem t.spin.variance (L3652–L3659), assembled from the finite
variance sum (L3740–L3783), planar identification (L3785–L3794),
and the rotational and complex-array normalization (L3796–L3802).
-/

public section

namespace SigmaModel

theorem SpinVariance.proof_of (hSum : SpinVarianceAccumulation.Stmt) :
    SpinVariance.Stmt :=
  spin_variance_assembly SpinSetupExists.proof LocFullPeriodMargin.proof hSum
    SpinVarianceImages.proof SpinCommonRows.proof SpinPlanarDecomposition.proof
    SpinPlanarRemainder.proof SpinMinusIntegrable.proof TraceRows.proof
    Covariance.proof Bg.CondLawRotation.proof

end SigmaModel
