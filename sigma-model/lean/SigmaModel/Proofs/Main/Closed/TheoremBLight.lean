module

public import SigmaModel.Proofs.Drift.FiniteSide.Closed.DriftFiniteSide
public import SigmaModel.Proofs.Drift.Grid.Scales
public import SigmaModel.Proofs.Drift.Intrinsic.Strength
public import SigmaModel.Proofs.Drift.OrdinaryTower.Closed.OrdinaryTower
public import SigmaModel.Proofs.Drift.Phi.Grid
public import SigmaModel.Proofs.Drift.Rate.Closed.DriftRate
public import SigmaModel.Proofs.Drift.Rate.Closed.OrdinaryRun
public import SigmaModel.Proofs.Drift.SquarePrefix.SquarePrefix
public import SigmaModel.Proofs.Main.TheoremB
public import SigmaModel.Proofs.Obs.Classes.SquareDensityClass
public import SigmaModel.Proofs.Step.BoxComparison.Closed.FormalBox

/-! `TheoremB.LightStmt`, the form of Theorem B without the density class: the inputs of `TheoremB.light_of` are proved. -/

public section

namespace SigmaModel

/-- `TheoremB.LightStmt` without open inputs. -/
theorem TheoremB.lightProof : TheoremB.LightStmt :=
  TheoremB.light_of
    SigmaModel.OrdinaryTower.proof
    SigmaModel.FormalBox.proof
    SigmaModel.DriftRate.proof
    SigmaModel.OrdinaryRun.proof
    SigmaModel.SquarePrefix.proof
    SigmaModel.SquareDensityClass.proof
    SigmaModel.DriftFiniteSide.proof
    SigmaModel.DriftNoExit.proof
    SigmaModel.DriftRegularIncrement.proof
    SigmaModel.DriftGridComparison.proof
    SigmaModel.DriftGridCalculus.proof
    SigmaModel.DriftIntrinsicStrength.proof

end SigmaModel
