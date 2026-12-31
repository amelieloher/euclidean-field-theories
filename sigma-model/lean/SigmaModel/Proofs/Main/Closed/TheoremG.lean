module

public import SigmaModel.Proofs.Bg.Lattice.Heat.PlaneHeatPast
public import SigmaModel.Proofs.Bg.Laws.Wasserstein.HNegSeparable
public import SigmaModel.Proofs.Bg.Paths.Noise.Isonormal
public import SigmaModel.Proofs.Bg.Process.Torus.Existence
public import SigmaModel.Proofs.Field.Anchor.Nonzero
public import SigmaModel.Proofs.Field.Laws.SpinPaths
public import SigmaModel.Proofs.Field.Paths.CutoffPaths
public import SigmaModel.Proofs.Field.Paths.LimitMoments
public import SigmaModel.Proofs.Field.Paths.ProfilePaths
public import SigmaModel.Proofs.Field.Unique.VersionUnique
public import SigmaModel.Proofs.FieldLimit.Coupling.Closed.FieldCoupling
public import SigmaModel.Proofs.FieldLimit.FourierCutoff.Proof
public import SigmaModel.Proofs.FieldLimit.IncrementValues.Closed.FieldIncrementValues
public import SigmaModel.Proofs.FieldLimit.Increments.Closed.FieldIncrements
public import SigmaModel.Proofs.FieldLimit.PathCoupling.PathCoupling
public import SigmaModel.Proofs.FieldLimit.Sobolev.Bound
public import SigmaModel.Proofs.FieldLimit.SobolevCoupling.Proof
public import SigmaModel.Proofs.Main.TheoremG

/-! `TheoremG.Stmt`: the inputs of `TheoremG.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TheoremG.Stmt` without open inputs. -/
theorem TheoremG.proof : TheoremG.Stmt :=
  TheoremG.proof_of
    SigmaModel.FieldProfilePathCoupling.proof
    SigmaModel.FieldSobolevPathCoupling.proof
    SigmaModel.FieldCoupling.proof
    SigmaModel.FieldFourierCutoff.proof
    SigmaModel.FieldSpinSobolevBound.proof
    SigmaModel.FieldIncrements.proof
    SigmaModel.FieldIncrementValues.proof
    SigmaModel.FieldLimitMoments.proof
    SigmaModel.FieldAnchorNonzero.proof
    SigmaModel.FieldSpinPaths.proof
    SigmaModel.FieldProfilePaths.proof
    SigmaModel.FieldCutoffPaths.proof
    SigmaModel.Bg.TorusProcessExists.proof
    SigmaModel.Bg.Isonormal.proof
    SigmaModel.Bg.HNegSeparable.proof
    SigmaModel.Bg.PlaneHeatPast.proof
    SigmaModel.FieldCutoffVersionUnique.proof

end SigmaModel
