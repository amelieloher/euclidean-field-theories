module

public import SigmaModel.Proofs.Step.NominalFold.ScaleInput
public import SigmaModel.Proofs.Obs.Covariance.Prediction
public import SigmaModel.Proofs.Exp.FarPrediction.Proof
public import SigmaModel.Proofs.Exp.FarResidual.Bounds
public import SigmaModel.Proofs.Exp.CentreChords.Proof
public import SigmaModel.Proofs.Exp.LargeStep.Margins
public import SigmaModel.Proofs.Exp.Failure.Proof
public import SigmaModel.Proofs.Exp.WindowDomain.Closed.RestrictedWindowDomain
public import SigmaModel.Proofs.Exp.MatrixDomain.Domain
public import SigmaModel.Proofs.Exp.Walks.Matrix
public import SigmaModel.Proofs.Exp.Integrands.Proof
public import SigmaModel.Proofs.Exp.WeightSplit.Proof
public import SigmaModel.Proofs.Exp.Components.SelectionsLocal
public import SigmaModel.Proofs.Exp.ProductIdentity.Identity
public import SigmaModel.Proofs.Exp.SquareTangent.Proof
public import SigmaModel.Proofs.Exp.SquareNormal.Assembly
public import SigmaModel.Proofs.Exp.BondTerms.Terms
public import SigmaModel.Proofs.Exp.LocalTerms.LocalTerms
public import SigmaModel.Proofs.Exp.MatrixTerms.Proof
public import SigmaModel.Proofs.Exp.ResidualTerms.Proof
public import SigmaModel.Proofs.Exp.TailTerms.Proof
public import SigmaModel.Proofs.Exp.PolynomialTerms.Proof
public import SigmaModel.Proofs.Exp.LocalTerms.OldLabels
public import SigmaModel.Proofs.Exp.LocalTerms.SingleLabels
public import SigmaModel.Proofs.Exp.Energy.Proof
public import SigmaModel.Proofs.Exp.MarkedJet.Proof
public import SigmaModel.Proofs.Exp.MarkedValue.Proof
public import SigmaModel.Proofs.Exp.Components.WeightLocal
public import SigmaModel.Proofs.Exp.TransferSmooth.Proof
public import SigmaModel.Proofs.Exp.TransferBound.Transfer
public import SigmaModel.Proofs.Exp.IntegralBase.Proof
public import SigmaModel.Proofs.Exp.Integral.Member
public import SigmaModel.Proofs.Exp.Integral.Assembly
public import SigmaModel.Proofs.Exp.LogCover.Closed.LogBounds
public import SigmaModel.Proofs.Exp.CoverChanges.ExpLog

/-! Assemble the proved disk-log inputs used in restoration (L1686–L1741, L6976–L7030). -/

public section

namespace SigmaModel.DiskSums

private theorem scales : LargeStep.Stmt := NominalFold.largeStepInput

private theorem matrixDomain : RestrictedMatrixWalkDomain.Stmt :=
  RestrictedMatrixWalkDomain.proof_of RestrictedWindowDomain.proof scales

private theorem integrandBounds : IntegrandBounded.Stmt :=
  IntegrandBounded.proof_of
    (MatrixWalkConvergence.proof_of matrixDomain RestrictedWindowDomain.proof)

private theorem selectionsLocalInput : SelectionsLocal.Stmt :=
  SelectionsLocal.proof_of (WeightSplit.proof_of scales integrandBounds) scales

private theorem farPredictionInput : FarPrediction.Stmt :=
  FarPrediction.proof_of Prediction.proof scales

private theorem squareInput : SquareError.Stmt :=
  SquareError.proof_of scales (SquareErrorTangent.proof_of scales)

private theorem localTermsInput : LocalTerms.Stmt :=
  LocalTerms.proof_of scales squareInput
    (FarBounds.proof_of farPredictionInput Prediction.proof scales)
    (TermsSmall.proof_of scales)

private theorem failureInput : FailureBound.Stmt :=
  FailureBound.proof_of
    (Margins.proof_of CountRawTail.scaleInput
      (CentreChords.proof_of Prediction.proof farPredictionInput scales)) scales

private theorem densityInput : DensityTransfer.Stmt :=
  DensityTransfer.proof_of scales (DensityTransferSmooth.proof_of CountRawTail.scaleInput)

private theorem integralInput : SelectionIntegral.Stmt :=
  SelectionIntegral.proof_of
    (SelectionIntegralBase.proof_of densityInput
      (MarkedJet.proof_of (EnergyLowerAt.proof_of scales) squareInput scales)
      failureInput scales (WeightLocal.proof_of scales) integrandBounds)
    (SelectionIntegralMember.proof_of
      (MarkedValue.proof_of (EnergyLowerAt.proof_of scales) squareInput scales)
      failureInput scales)
    (SingleLabels.proof_of scales)

private theorem selectionInput : SelectionBound.Stmt :=
  SelectionBound.proof_of scales localTermsInput (MatrixTerms.proof_of scales)
    (ResidualTerms.proof_of matrixDomain scales) (TailTerms.proof_of scales)
    (PolynomialTerms.proof_of scales) (OldLabels.proof_of scales)
    (SingleLabels.proof_of scales) integralInput

/-- The raw disk logarithm has no open inputs in the restoration part. -/
theorem expLogInput : ExpLogDisk.Stmt :=
  ExpLogDisk.proof_of scales selectionsLocalInput
    (ProductIdentity.proof_of CountRawTail.scaleInput) selectionInput LogBounds.proof

end SigmaModel.DiskSums
