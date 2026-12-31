module

public import SigmaModel.Proofs.Spin.MeanLinear.Comparison

/-!
# Descendant averages
SpinMeans, L3608–L3617, assembled from the axis estimates and linear comparison.
-/

public section

namespace SigmaModel

theorem SpinMeans.proof_of (hAxis : SpinMeanAxisMoments.Stmt)
    (hPred : SpinPrediction.Stmt) (hFields : SpinErrorFields.Stmt) : SpinMeans.Stmt :=
  spin_means_assembly hAxis HarmonicNorm.proof
    (SpinMeanLinearComparison.proof_of hPred hFields)

end SigmaModel
