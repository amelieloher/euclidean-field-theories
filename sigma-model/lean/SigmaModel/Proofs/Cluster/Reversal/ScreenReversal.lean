module

public import SigmaModel.Statements.Cluster.Assembly
public import SigmaModel.Proofs.Cluster.Cells.Independence
public import SigmaModel.Proofs.Cluster.Cells.MeanFlip
public import SigmaModel.Proofs.Cluster.Energy.LabelEnergy
public import SigmaModel.Proofs.Cluster.Selection.Increment
public import SigmaModel.Proofs.Cluster.Selection.PosteriorSymmetry

/-!
# ScreenReversal
At L6169–L6177 the component flip preserves the label weight and negates the spin moment.
The finite sum cancels even on slices of zero total weight.
-/

public section

namespace SigmaModel

theorem ScreenReversal.proof : ScreenReversal.Stmt :=
  screenReversal_assembly ScreenLabelEnergy.proof ScreenIncrement.proof
    ScreenPosteriorSymmetry.proof ScreenCellIndependence.proof ScreenCellMeanFlip.proof

end SigmaModel
