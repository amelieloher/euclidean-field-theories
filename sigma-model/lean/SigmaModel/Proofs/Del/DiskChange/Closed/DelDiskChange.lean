module

public import SigmaModel.Proofs.Compact.GridFacts.Schedule
public import SigmaModel.Proofs.Compact.Laws.LawGuards
public import SigmaModel.Proofs.Del.Assembled.Closed.DelProductBalls
public import SigmaModel.Proofs.Del.Assembled.Closed.DelRefinedPaths
public import SigmaModel.Proofs.Del.ChildFaces.Faces
public import SigmaModel.Proofs.Del.CombinedCost.FixedTests
public import SigmaModel.Proofs.Del.DiskChange.Proof
public import SigmaModel.Proofs.Del.InitialRecovery.Proof
public import SigmaModel.Proofs.Del.LevelTests.Proof
public import SigmaModel.Proofs.Del.MicroscopicBalls.Proof
public import SigmaModel.Proofs.Del.PathEnvelopes.Ball
public import SigmaModel.Proofs.Del.PathEnvelopes.Microscopic
public import SigmaModel.Proofs.Del.RefinedLaws.Closed.DelRefinedLaws
public import SigmaModel.Proofs.Grad.ProjectionVariance.AllOmission
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Join.Lattice.Lattice

/-! `DelDiskChange.Stmt`: the inputs of `DelDiskChange.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `DelDiskChange.Stmt` without open inputs. -/
theorem DelDiskChange.proof : DelDiskChange.Stmt :=
  DelDiskChange.proof_of
    SigmaModel.DelChildFaces.proof
    SigmaModel.DelRefinedLaws.proof
    SigmaModel.DelRefinedPaths.proof
    SigmaModel.DelBallPathEnvelope.proof
    SigmaModel.DelProductBalls.proof
    SigmaModel.HistoryNormalisation.proof
    SigmaModel.DelInitialRecovery.proof
    SigmaModel.JoinLattice.proof
    SigmaModel.DelMicroscopicPathEnvelope.proof
    SigmaModel.DelMicroscopicBalls.proof
    SigmaModel.DelCombinedCost.proof
    SigmaModel.DelLevelTests.proof
    SigmaModel.CompactScheduleLegal.proof
    SigmaModel.CompactLawGuards.proof
    SigmaModel.GradAllOmissionGradients.proof

end SigmaModel
