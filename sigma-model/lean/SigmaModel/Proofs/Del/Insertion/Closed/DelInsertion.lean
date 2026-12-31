module

public import SigmaModel.Proofs.Compact.GridFacts.Schedule
public import SigmaModel.Proofs.Compact.Laws.LawGuards
public import SigmaModel.Proofs.Del.Assembled.Closed.DelProductBalls
public import SigmaModel.Proofs.Del.ChildFaces.Faces
public import SigmaModel.Proofs.Del.ChildInsertionPath.Closed
public import SigmaModel.Proofs.Del.CombinedCost.FixedTests
public import SigmaModel.Proofs.Del.InitialRecovery.Proof
public import SigmaModel.Proofs.Del.Insertion.Proof
public import SigmaModel.Proofs.Del.InsertionGeometry.Proof
public import SigmaModel.Proofs.Del.InsertionImage.Closed.DelInsertionImage
public import SigmaModel.Proofs.Del.LevelTests.Proof
public import SigmaModel.Proofs.Del.MicroscopicInsertion.Proof
public import SigmaModel.Proofs.Del.PairedReverse.Closed.DelPairedReverse
public import SigmaModel.Proofs.Del.PathEnvelopes.Ball
public import SigmaModel.Proofs.Grad.ProjectionVariance.AllOmission
public import SigmaModel.Proofs.Hist.JointLaw.Main
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.ObservationKernel.Closed.HistoryObservationKernel

/-! `DelInsertion.Stmt`: the inputs of `DelInsertion.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `DelInsertion.Stmt` without open inputs. -/
theorem DelInsertion.proof : DelInsertion.Stmt :=
  DelInsertion.proof_of
    SigmaModel.HistoryNormalisation.proof
    SigmaModel.HistoryJointLaw.proof
    SigmaModel.HistoryObservationKernel.proof
    SigmaModel.DelInitialRecovery.proof
    SigmaModel.DelMicroscopicInsertion.proof
    SigmaModel.DelPairedReverse.proof
    SigmaModel.DelInsertionImage.proof
    SigmaModel.DelChildInsertionPath.proof
    SigmaModel.DelBallPathEnvelope.proof
    SigmaModel.DelProductBalls.proof
    SigmaModel.DelChildFaces.proof
    SigmaModel.DelCombinedCost.proof
    SigmaModel.DelInsertionGeometry.proof
    SigmaModel.DelLevelTests.proof
    SigmaModel.CompactScheduleLegal.proof
    SigmaModel.CompactLawGuards.proof
    SigmaModel.GradAllOmissionGradients.proof

end SigmaModel
