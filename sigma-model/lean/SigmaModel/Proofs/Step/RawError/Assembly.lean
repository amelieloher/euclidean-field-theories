module

public import SigmaModel.Proofs.Step.RawError.Pieces
public import SigmaModel.Proofs.Step.RawError.Away
public import SigmaModel.Proofs.Step.FoldGather.Gather
public import SigmaModel.Proofs.Step.FoldGather.SmallCovariant
public import SigmaModel.Proofs.Step.BallTransport.Proof
public import SigmaModel.Proofs.Step.Nominal.FormalBudget
public import SigmaModel.Proofs.Step.FoldTerm.Proof
public import SigmaModel.Proofs.Step.NominalFold.ScaleInput
public import SigmaModel.Proofs.Step.LowKernels.Assembly
public import SigmaModel.Proofs.Step.FormalBounds.Assembly
public import SigmaModel.Proofs.Step.SmoothSinglesAgreement.Proof
public import SigmaModel.Proofs.Exp.TorusGeometry.Proof
public import SigmaModel.Proofs.Step.Taylor.Proof
public import SigmaModel.Proofs.Exp.Agreement.Proof
public import SigmaModel.Proofs.Step.RawStructure.Proof
public import SigmaModel.Proofs.Step.NominalFold.Absolute
public import SigmaModel.Proofs.Step.Nominal.Proof
public import SigmaModel.Proofs.Step.DiskSums.ExpInput

/-! RawError (L2064–L2095, L2114), assembled from the three raw error estimates. -/

public section

namespace SigmaModel

theorem RawError.proof_of (hC : Contract.Stmt)
    (hIntegral : TorusSelectionIntegral.Stmt) (hM : LowMoments.Stmt)
    (hL : LowAway.Stmt) : RawError.Stmt :=
  rawError RawErrorPieces.proof DiskSums.expLogInput (hC true) hM
    (LowKernels.proof_of NominalFold.largeStepInput FormalBounds.proof)
    (ModelTaylor.proof_of NominalFold.largeStepInput)
    (RawAgreement.proof_of (OutputAgrees.proof_of hIntegral) false) hL
    (NominalTerms.proof_of NominalFold.largeStepInput)
    StepIncrementBound.proof FoldGather.proof FoldSmallCovariant.proof
    NominalFoldAbsolute.proof
    (OutputAgrees.proof_of hIntegral)
    (SmoothSinglesAgreement.proof_of TorusSelectionGeometry.proof hIntegral)
    NominalFold.largeStepInput FoldTermBound.proof NominalRegularity.proof
    LowBallTransport.proof (RawError.rawAwayFromLog DiskSums.expLogInput)

end SigmaModel
