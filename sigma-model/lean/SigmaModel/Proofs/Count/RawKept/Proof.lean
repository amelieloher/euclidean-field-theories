module

public import SigmaModel.Proofs.Count.RawKept.SmoothCase
public import SigmaModel.Proofs.Count.RawKept.CoverCase
import SigmaModel.Proofs.Count.RawTail.Inputs
import SigmaModel.Proofs.Count.RawTail.ScaleInput
import SigmaModel.Proofs.Exp.WeightMixed.Proof
import SigmaModel.Proofs.Exp.WeightLaw.Continuity
import SigmaModel.Proofs.Exp.WindowDomain.Closed.RestrictedWindowDomain
import SigmaModel.Proofs.Exp.MatrixDomain.Domain
import SigmaModel.Proofs.Exp.Walks.Matrix
import SigmaModel.Proofs.Exp.Integrands.Proof

/-! CountRuleRawKeptNear, the retained-pattern comparison of L7073–L7092. -/

public section

namespace SigmaModel

theorem CountRuleRawKeptNear.proof_of (hLaw : WeightLawContinuity.Stmt)
    (hFactor : WeightFactorContinuity.Stmt) (ht : WeightTranslation.Stmt) :
    CountRuleRawKeptNear.Stmt := by
  obtain ⟨hS, hL, hB⟩ := CountRawTail.inputs CountRawTail.scaleInput
  have hWindow := RestrictedWindowDomain.proof
  have hMatrix := RestrictedMatrixWalkDomain.proof_of hWindow hS
  have hWalk := MatrixWalkConvergence.proof_of hMatrix hWindow
  have hBounded := IntegrandBounded.proof_of hWalk
  have hw := WeightContinuity.proof_of (WeightMixedDomain.proof_of hBounded) hLaw hFactor
  intro p hp cover
  cases cover
  · exact CountRawKept.smooth_case p hp hw ht hS hL hB
  · exact CountRawKept.cover_case p hp hw ht hS hL hB

end SigmaModel
