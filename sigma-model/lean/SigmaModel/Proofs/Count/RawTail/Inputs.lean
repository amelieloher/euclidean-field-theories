module

public import SigmaModel.Statements.Exp.Main
public import SigmaModel.Statements.Exp.Scales
public import SigmaModel.Statements.Obs.Scales
import SigmaModel.Proofs.Exp.LargeStep.Scales
import SigmaModel.Proofs.Exp.WindowDomain.Closed.RestrictedWindowDomain
import SigmaModel.Proofs.Exp.MatrixDomain.Domain
import SigmaModel.Proofs.Exp.Walks.Matrix
import SigmaModel.Proofs.Exp.Integrands.Proof
import SigmaModel.Proofs.Exp.WeightSplit.Proof
import SigmaModel.Proofs.Exp.Components.SelectionsLocal
import SigmaModel.Proofs.Obs.Covariance.Prediction
import SigmaModel.Proofs.Exp.FarPrediction.Proof
import SigmaModel.Proofs.Exp.FarResidual.Bounds
import SigmaModel.Proofs.Exp.SquareNormal.Assembly
import SigmaModel.Proofs.Exp.SquareTangent.Proof
import SigmaModel.Proofs.Exp.BondTerms.Terms
import SigmaModel.Proofs.Exp.LocalTerms.LocalTerms
import SigmaModel.Proofs.Exp.LocalTerms.OldLabels
import SigmaModel.Proofs.Exp.LocalTerms.SingleLabels
import SigmaModel.Proofs.Exp.MatrixTerms.Proof
import SigmaModel.Proofs.Exp.ResidualTerms.Proof
import SigmaModel.Proofs.Exp.TailTerms.Proof
import SigmaModel.Proofs.Exp.PolynomialTerms.Proof
import SigmaModel.Proofs.Exp.CentreChords.Proof
import SigmaModel.Proofs.Exp.LargeStep.Margins
import SigmaModel.Proofs.Exp.Failure.Proof
import SigmaModel.Proofs.Exp.Energy.Proof
import SigmaModel.Proofs.Exp.MarkedValue.Proof
import SigmaModel.Proofs.Exp.MarkedJet.Proof
import SigmaModel.Proofs.Exp.TransferSmooth.Proof
import SigmaModel.Proofs.Exp.TransferBound.Transfer
import SigmaModel.Proofs.Exp.IntegralBase.Proof
import SigmaModel.Proofs.Exp.Integral.Member
import SigmaModel.Proofs.Exp.Integral.Assembly

/-! Close the intermediate log-estimate inputs of CountRuleRawTail (L7062–L7071). -/

public section

namespace SigmaModel.CountRawTail

/-- All three raw logarithm inputs follow from the common scalar scale estimates. -/
theorem inputs (hScales : LargeScales.Stmt) :
    LargeStep.Stmt ∧ SelectionsLocal.Stmt ∧ SelectionBound.Stmt := by
  have hLarge := LargeStep.proof_of hScales
  have hWindow := RestrictedWindowDomain.proof
  have hMatrix := RestrictedMatrixWalkDomain.proof_of hWindow hLarge
  have hWalk := MatrixWalkConvergence.proof_of hMatrix hWindow
  have hBounded := IntegrandBounded.proof_of hWalk
  have hSplit := WeightSplit.proof_of hLarge hBounded
  have hLocal := SelectionsLocal.proof_of hSplit hLarge
  have hFar := FarPrediction.proof_of Prediction.proof hLarge
  have hCentre := CentreChords.proof_of Prediction.proof hFar hLarge
  have hMargins := Margins.proof_of hScales hCentre
  have hFail := FailureBound.proof_of hMargins hLarge
  have hSquare := SquareError.proof_of hLarge (SquareErrorTangent.proof_of hLarge)
  have hE := EnergyLowerAt.proof_of hLarge
  have hMark := MarkedValue.proof_of hE hSquare hLarge
  have hJet := MarkedJet.proof_of hE hSquare hLarge
  have hDensity := DensityTransfer.proof_of hLarge (DensityTransferSmooth.proof_of hScales)
  have hSingle := SingleLabels.proof_of hLarge
  have hBase := SelectionIntegralBase.proof_of hDensity hJet hFail hLarge
    (WeightLocal.proof_of hLarge) hBounded
  have hMember := SelectionIntegralMember.proof_of hMark hFail hLarge
  have hIntegral := SelectionIntegral.proof_of hBase hMember hSingle
  have hTerms := LocalTerms.proof_of hLarge hSquare
    (FarBounds.proof_of hFar Prediction.proof hLarge) (TermsSmall.proof_of hLarge)
  exact ⟨hLarge, hLocal, SelectionBound.proof_of hLarge hTerms
    (MatrixTerms.proof_of hLarge) (ResidualTerms.proof_of hMatrix hLarge)
    (TailTerms.proof_of hLarge) (PolynomialTerms.proof_of hLarge)
    (OldLabels.proof_of hLarge) hSingle hIntegral⟩

end SigmaModel.CountRawTail
