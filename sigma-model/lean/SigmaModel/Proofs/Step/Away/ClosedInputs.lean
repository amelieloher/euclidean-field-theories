module

public import SigmaModel.Proofs.Step.Away.LogInput
public import SigmaModel.Proofs.Exp.ResidualTerms.Proof
public import SigmaModel.Proofs.Exp.MatrixDomain.Domain
public import SigmaModel.Proofs.Exp.WindowDomain.Closed.RestrictedWindowDomain
public import SigmaModel.Proofs.Exp.LocalTerms.LocalTerms
public import SigmaModel.Proofs.Exp.SquareNormal.Assembly
public import SigmaModel.Proofs.Exp.SquareTangent.Proof
public import SigmaModel.Proofs.Exp.FarResidual.Bounds
public import SigmaModel.Proofs.Exp.FarPrediction.Proof
public import SigmaModel.Proofs.Exp.BondTerms.Terms
public import SigmaModel.Proofs.Obs.Covariance.Prediction
public import SigmaModel.Proofs.Exp.Components.SelectionsLocal
public import SigmaModel.Proofs.Exp.WeightSplit.Proof
public import SigmaModel.Proofs.Exp.Integrands.Proof
public import SigmaModel.Proofs.Exp.Walks.Matrix
public import SigmaModel.Proofs.Exp.Integral.Assembly
public import SigmaModel.Proofs.Exp.IntegralBase.Proof
public import SigmaModel.Proofs.Exp.Integral.Member
public import SigmaModel.Proofs.Exp.TransferBound.Transfer
public import SigmaModel.Proofs.Exp.TransferSmooth.Proof
public import SigmaModel.Proofs.Exp.Energy.Proof
public import SigmaModel.Proofs.Exp.MarkedJet.Proof
public import SigmaModel.Proofs.Exp.MarkedValue.Proof
public import SigmaModel.Proofs.Exp.Failure.Proof
public import SigmaModel.Proofs.Exp.LargeStep.Margins
public import SigmaModel.Proofs.Exp.CentreChords.Proof
public import SigmaModel.Proofs.Exp.Components.WeightLocal
/-! Closed input assemblies for LowAway (L2008–L2010) from the bounds of Section 5. -/

public section

namespace SigmaModel.Away
/-- The local exponent envelope at L1580–L1589. -/
theorem localInput : LocalTerms.Stmt :=
  LocalTerms.proof_of largeStep
    (SquareError.proof_of largeStep (SquareErrorTangent.proof_of largeStep))
    (FarBounds.proof_of (FarPrediction.proof_of Prediction.proof largeStep)
      Prediction.proof largeStep) (TermsSmall.proof_of largeStep)
private theorem integrandInput : IntegrandBounded.Stmt :=
  IntegrandBounded.proof_of (MatrixWalkConvergence.proof_of
    (RestrictedMatrixWalkDomain.proof_of RestrictedWindowDomain.proof largeStep)
    RestrictedWindowDomain.proof)
/-- Locality of selections at L1484–L1487. -/
theorem localSelectionInput : SelectionsLocal.Stmt :=
  SelectionsLocal.proof_of (WeightSplit.proof_of largeStep integrandInput) largeStep
/-- The integrated selection bounds at L1547–L1554. -/
theorem integralInput : SelectionIntegral.Stmt := by
  have hE := EnergyLowerAt.proof_of largeStep
  have hSq := SquareError.proof_of largeStep (SquareErrorTangent.proof_of largeStep)
  have hFail := FailureBound.proof_of (Margins.proof_of CountRawTail.scaleInput
    (CentreChords.proof_of Prediction.proof (FarPrediction.proof_of Prediction.proof largeStep)
      largeStep)) largeStep
  exact selectionIntegral
    (SelectionIntegralBase.proof_of
      (DensityTransfer.proof_of largeStep (DensityTransferSmooth.proof_of CountRawTail.scaleInput))
      (MarkedJet.proof_of hE hSq largeStep) hFail largeStep
      (WeightLocal.proof_of largeStep) integrandInput)
    (SelectionIntegralMember.proof_of (MarkedValue.proof_of hE hSq largeStep)
      hFail largeStep) (SingleLabels.proof_of largeStep)


end SigmaModel.Away
