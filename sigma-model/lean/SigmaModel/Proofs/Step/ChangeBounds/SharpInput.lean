module

public import SigmaModel.Proofs.Step.ChangeBounds.SharpLog
public import SigmaModel.Proofs.Step.DiskSums.ExpInput

/-! Closed selection inputs to the order-two estimate (L1547–L1559 and L1722–L1741).
The assembly follows sigma-model, `SigmaModel/Proofs/Step/DiskSums/ExpInput.lean`. -/

public section

namespace SigmaModel.ChangeBudget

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

theorem sharp_raw (n : ℕ) (Cl : StepClass) (s : ℝ)
    (hn : 3 ≤ n) (hCl : Cl.IsValid) (hs : 0 ≤ s) :
    ForBulk (disk := true) n Cl fun m K r _ _ _ _ _ X =>
      X.smoothOut.IsRegular X.T' r X.M' X.u' s (K * X.eps^2 * X.big^m) :=
  (sharp_log_of scales selectionsLocalInput selectionInput n Cl s hn hCl hs).forBulk (by omega)

end SigmaModel.ChangeBudget
