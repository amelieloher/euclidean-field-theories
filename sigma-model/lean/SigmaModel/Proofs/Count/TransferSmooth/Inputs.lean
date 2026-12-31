module

public import SigmaModel.Proofs.Count.RawTail.ScaleInput
public import SigmaModel.Proofs.Exp.LargeStep.Scales
public import SigmaModel.Proofs.Exp.WindowDomain.Closed.RestrictedWindowDomain
public import SigmaModel.Proofs.Exp.MatrixDomain.Domain
public import SigmaModel.Proofs.Exp.Walks.Matrix
public import SigmaModel.Proofs.Exp.Integrands.Proof
public import SigmaModel.Proofs.Exp.WeightSplit.Proof
public import SigmaModel.Proofs.Exp.Components.SelectionsLocal
public import SigmaModel.Proofs.Exp.ProductIdentity.Identity
public import SigmaModel.Proofs.Exp.SquareTangent.Proof
public import SigmaModel.Proofs.Exp.SquareNormal.Assembly
public import SigmaModel.Proofs.Obs.Covariance.Prediction
public import SigmaModel.Proofs.Exp.FarPrediction.Proof
public import SigmaModel.Proofs.Exp.FarResidual.Bounds
public import SigmaModel.Proofs.Exp.BondTerms.Terms
public import SigmaModel.Proofs.Exp.LocalTerms.LocalTerms
public import SigmaModel.Proofs.Exp.MatrixTerms.Proof
public import SigmaModel.Proofs.Exp.ResidualTerms.Proof
public import SigmaModel.Proofs.Exp.TailTerms.Proof
public import SigmaModel.Proofs.Exp.PolynomialTerms.Proof
public import SigmaModel.Proofs.Exp.LocalTerms.OldLabels
public import SigmaModel.Proofs.Exp.LocalTerms.SingleLabels
public import SigmaModel.Proofs.Exp.TransferSmooth.Proof
public import SigmaModel.Proofs.Exp.TransferBound.Transfer
public import SigmaModel.Proofs.Exp.Energy.Proof
public import SigmaModel.Proofs.Exp.MarkedJet.Proof
public import SigmaModel.Proofs.Exp.CentreChords.Proof
public import SigmaModel.Proofs.Exp.LargeStep.Margins
public import SigmaModel.Proofs.Exp.Failure.Proof
public import SigmaModel.Proofs.Exp.Components.WeightLocal
public import SigmaModel.Proofs.Exp.IntegralBase.Proof
public import SigmaModel.Proofs.Exp.MarkedValue.Proof
public import SigmaModel.Proofs.Exp.Integral.Member
public import SigmaModel.Proofs.Exp.Integral.Assembly
public import SigmaModel.Proofs.Exp.LogCover.Closed.LogBounds
public import SigmaModel.Proofs.Exp.CoverChanges.ExpLog
public import SigmaModel.Proofs.Step.Nominal.Proof

/-! # Closed prerequisites of CountTransferStrength and CountTransferSmooth (L7005–L7021).
Assemble the already checked upstream proof terms in dependency order. -/

public section

namespace SigmaModel.CountTransfer

theorem largeInput : LargeStep.Stmt :=
  LargeStep.proof_of CountRawTail.scaleInput

private theorem inputRestrictedMatrixWalkDomain : RestrictedMatrixWalkDomain.Stmt :=
  RestrictedMatrixWalkDomain.proof_of RestrictedWindowDomain.proof largeInput

private theorem inputMatrixWalkConvergence : MatrixWalkConvergence.Stmt :=
  MatrixWalkConvergence.proof_of inputRestrictedMatrixWalkDomain RestrictedWindowDomain.proof

private theorem inputIntegrandBounded : IntegrandBounded.Stmt :=
  IntegrandBounded.proof_of inputMatrixWalkConvergence

private theorem inputWeightSplit : WeightSplit.Stmt :=
  WeightSplit.proof_of largeInput inputIntegrandBounded

private theorem inputSelectionsLocal : SelectionsLocal.Stmt :=
  SelectionsLocal.proof_of inputWeightSplit largeInput

private theorem inputProductIdentity : ProductIdentity.Stmt :=
  ProductIdentity.proof_of CountRawTail.scaleInput

private theorem inputSquareErrorTangent : SquareErrorTangent.Stmt :=
  SquareErrorTangent.proof_of largeInput

private theorem inputSquareError : SquareError.Stmt :=
  SquareError.proof_of largeInput inputSquareErrorTangent

private theorem inputFarPrediction : FarPrediction.Stmt :=
  FarPrediction.proof_of Prediction.proof largeInput

private theorem inputFarBounds : FarBounds.Stmt :=
  FarBounds.proof_of inputFarPrediction Prediction.proof largeInput

private theorem inputTermsSmall : TermsSmall.Stmt :=
  TermsSmall.proof_of largeInput

private theorem inputLocalTerms : LocalTerms.Stmt :=
  LocalTerms.proof_of largeInput inputSquareError inputFarBounds inputTermsSmall

private theorem inputMatrixTerms : MatrixTerms.Stmt :=
  MatrixTerms.proof_of largeInput

private theorem inputResidualTerms : ResidualTerms.Stmt :=
  ResidualTerms.proof_of inputRestrictedMatrixWalkDomain largeInput

private theorem inputTailTerms : TailTerms.Stmt :=
  TailTerms.proof_of largeInput

private theorem inputPolynomialTerms : PolynomialTerms.Stmt :=
  PolynomialTerms.proof_of largeInput

private theorem inputOldLabels : OldLabels.Stmt :=
  OldLabels.proof_of largeInput

private theorem inputSingleLabels : SingleLabels.Stmt :=
  SingleLabels.proof_of largeInput

private theorem inputDensityTransferSmooth : DensityTransferSmooth.Stmt :=
  DensityTransferSmooth.proof_of CountRawTail.scaleInput

private theorem inputDensityTransfer : DensityTransfer.Stmt :=
  DensityTransfer.proof_of largeInput inputDensityTransferSmooth

private theorem inputEnergyLowerAt : EnergyLowerAt.Stmt :=
  EnergyLowerAt.proof_of largeInput

private theorem inputMarkedJet : MarkedJet.Stmt :=
  MarkedJet.proof_of inputEnergyLowerAt inputSquareError largeInput

private theorem inputCentreChords : CentreChords.Stmt :=
  CentreChords.proof_of Prediction.proof inputFarPrediction largeInput

private theorem inputMargins : Margins.Stmt :=
  Margins.proof_of CountRawTail.scaleInput inputCentreChords

private theorem inputFailureBound : FailureBound.Stmt :=
  FailureBound.proof_of inputMargins largeInput

private theorem inputWeightLocal : WeightLocal.Stmt :=
  WeightLocal.proof_of largeInput

private theorem inputSelectionIntegralBase : SelectionIntegralBase.Stmt :=
  SelectionIntegralBase.proof_of inputDensityTransfer inputMarkedJet inputFailureBound largeInput
    inputWeightLocal inputIntegrandBounded

private theorem inputMarkedValue : MarkedValue.Stmt :=
  MarkedValue.proof_of inputEnergyLowerAt inputSquareError largeInput

private theorem inputSelectionIntegralMember : SelectionIntegralMember.Stmt :=
  SelectionIntegralMember.proof_of inputMarkedValue inputFailureBound largeInput

private theorem inputSelectionIntegral : SelectionIntegral.Stmt :=
  SelectionIntegral.proof_of inputSelectionIntegralBase inputSelectionIntegralMember
    inputSingleLabels

private theorem inputSelectionBound : SelectionBound.Stmt :=
  SelectionBound.proof_of largeInput inputLocalTerms inputMatrixTerms inputResidualTerms
    inputTailTerms inputPolynomialTerms inputOldLabels inputSingleLabels inputSelectionIntegral

theorem expLogInput : ExpLogDisk.Stmt :=
  ExpLogDisk.proof_of largeInput inputSelectionsLocal inputProductIdentity inputSelectionBound
    LogBounds.proof

theorem nominalInput : NominalTerms.Stmt :=
  NominalTerms.proof_of largeInput

end SigmaModel.CountTransfer
