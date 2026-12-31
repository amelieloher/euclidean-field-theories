module

public import SigmaModel.Proofs.Count.RawTail.ScaleInput
public import SigmaModel.Proofs.Exp.CoverChanges.ExpLog
public import SigmaModel.Proofs.Exp.LargeStep.Scales
public import SigmaModel.Proofs.Exp.LargeStep.Margins
public import SigmaModel.Proofs.Exp.Components.SelectionsLocal
public import SigmaModel.Proofs.Exp.ProductIdentity.Identity
public import SigmaModel.Proofs.Exp.Integral.Assembly
public import SigmaModel.Proofs.Exp.IntegralBase.Proof
public import SigmaModel.Proofs.Exp.Integral.Member
public import SigmaModel.Proofs.Exp.LogCover.Closed.LogBounds
public import SigmaModel.Proofs.Exp.WeightSplit.Proof
public import SigmaModel.Proofs.Exp.MatrixDomain.Domain
public import SigmaModel.Proofs.Exp.WindowDomain.Closed.RestrictedWindowDomain
public import SigmaModel.Proofs.Exp.Walks.Matrix
public import SigmaModel.Proofs.Exp.Integrands.Proof
public import SigmaModel.Proofs.Exp.LocalTerms.LocalTerms
public import SigmaModel.Proofs.Exp.LocalTerms.OldLabels
public import SigmaModel.Proofs.Exp.LocalTerms.SingleLabels
public import SigmaModel.Proofs.Exp.MatrixTerms.Proof
public import SigmaModel.Proofs.Exp.ResidualTerms.Proof
public import SigmaModel.Proofs.Exp.TailTerms.Proof
public import SigmaModel.Proofs.Exp.PolynomialTerms.Proof
public import SigmaModel.Proofs.Exp.SquareNormal.Assembly
public import SigmaModel.Proofs.Exp.SquareTangent.Proof
public import SigmaModel.Proofs.Exp.FarResidual.Bounds
public import SigmaModel.Proofs.Exp.FarPrediction.Proof
public import SigmaModel.Proofs.Obs.Covariance.Prediction
public import SigmaModel.Proofs.Exp.BondTerms.Terms
public import SigmaModel.Proofs.Exp.TransferBound.Transfer
public import SigmaModel.Proofs.Exp.TransferSmooth.Proof
public import SigmaModel.Proofs.Exp.MarkedJet.Proof
public import SigmaModel.Proofs.Exp.MarkedValue.Proof
public import SigmaModel.Proofs.Exp.Energy.Proof
public import SigmaModel.Proofs.Exp.Failure.Proof
public import SigmaModel.Proofs.Exp.CentreChords.Proof
public import SigmaModel.Proofs.Step.Nominal.Proof

/-! Close the scale, logarithm, and nominal inputs of disk restoration (L1686–L1694,
L2082–L2095 and L6974–L7030) using the existing analytic proofs. -/

public section

namespace SigmaModel.DiskHolomorphic

theorem scaleInput : LargeStep.Stmt :=
  LargeStep.proof_of CountRawTail.scaleInput

theorem nominalInput : NominalTerms.Stmt :=
  NominalTerms.proof_of scaleInput

private theorem matrixInput : RestrictedMatrixWalkDomain.Stmt :=
  RestrictedMatrixWalkDomain.proof_of RestrictedWindowDomain.proof scaleInput

private theorem integrandInput : IntegrandBounded.Stmt :=
  IntegrandBounded.proof_of
    (MatrixWalkConvergence.proof_of matrixInput RestrictedWindowDomain.proof)

private theorem localInput : SelectionsLocal.Stmt :=
  SelectionsLocal.proof_of (WeightSplit.proof_of scaleInput integrandInput) scaleInput

private theorem farPredictionInput : FarPrediction.Stmt :=
  FarPrediction.proof_of Prediction.proof scaleInput

private theorem squareInput : SquareError.Stmt :=
  SquareError.proof_of scaleInput (SquareErrorTangent.proof_of scaleInput)

private theorem failureInput : FailureBound.Stmt :=
  FailureBound.proof_of
    (Margins.proof_of CountRawTail.scaleInput
      (CentreChords.proof_of Prediction.proof farPredictionInput scaleInput)) scaleInput

private theorem markedJetInput : MarkedJet.Stmt :=
  MarkedJet.proof_of (EnergyLowerAt.proof_of scaleInput) squareInput scaleInput

private theorem markedValueInput : MarkedValue.Stmt :=
  MarkedValue.proof_of (EnergyLowerAt.proof_of scaleInput) squareInput scaleInput

private theorem integralInput : SelectionIntegral.Stmt :=
  SelectionIntegral.proof_of
    (SelectionIntegralBase.proof_of
      (DensityTransfer.proof_of scaleInput
        (DensityTransferSmooth.proof_of CountRawTail.scaleInput))
      markedJetInput failureInput scaleInput (WeightLocal.proof_of scaleInput) integrandInput)
    (SelectionIntegralMember.proof_of markedValueInput failureInput scaleInput)
    (SingleLabels.proof_of scaleInput)

private theorem selectionInput : SelectionBound.Stmt :=
  SelectionBound.proof_of scaleInput
    (LocalTerms.proof_of scaleInput squareInput
      (FarBounds.proof_of farPredictionInput Prediction.proof scaleInput)
      (TermsSmall.proof_of scaleInput))
    (MatrixTerms.proof_of scaleInput) (ResidualTerms.proof_of matrixInput scaleInput)
    (TailTerms.proof_of scaleInput) (PolynomialTerms.proof_of scaleInput)
    (OldLabels.proof_of scaleInput) (SingleLabels.proof_of scaleInput) integralInput

theorem logInput : ExpLogDisk.Stmt :=
  ExpLogDisk.proof_of scaleInput localInput
    (ProductIdentity.proof_of CountRawTail.scaleInput) selectionInput LogBounds.proof

end SigmaModel.DiskHolomorphic
