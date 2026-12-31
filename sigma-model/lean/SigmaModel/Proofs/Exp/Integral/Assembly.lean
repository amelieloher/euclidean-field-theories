module

public import SigmaModel.Statements.Exp.AssemblyWeights
public import SigmaModel.Proofs.Exp.Tests.SelectionTests
public import SigmaModel.Proofs.Exp.SmoothTerms.Proof

/-! SelectionIntegral (L1547–L1554, L1660–L1675) and SelectionBound (L1547–L1559). -/

public section

namespace SigmaModel

theorem SelectionIntegral.proof_of (hBase : SelectionIntegralBase.Stmt)
    (hMember : SelectionIntegralMember.Stmt) (hSingle : SingleLabels.Stmt) :
    SelectionIntegral.Stmt :=
  selectionIntegral hBase hMember hSingle

theorem SelectionBound.proof_of (hScale : LargeStep.Stmt) (hLocal : LocalTerms.Stmt)
    (hMatrix : MatrixTerms.Stmt) (hResidual : ResidualTerms.Stmt) (hTail : TailTerms.Stmt)
    (hPoly : PolynomialTerms.Stmt) (hOld : OldLabels.Stmt) (hSingle : SingleLabels.Stmt)
    (hIntegral : SelectionIntegral.Stmt) : SelectionBound.Stmt :=
  selectionBound hScale SelectionTests.proof hLocal hMatrix hResidual hTail hPoly
    SmoothTerms.proof hOld hSingle hIntegral

end SigmaModel
