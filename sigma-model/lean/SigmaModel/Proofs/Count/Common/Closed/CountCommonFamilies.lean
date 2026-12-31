module

public import SigmaModel.Proofs.Count.Common.Families
public import SigmaModel.Proofs.Drift.Triangular.Decay
public import SigmaModel.Proofs.Step.BoxComparison.Closed.FormalBox
public import SigmaModel.Proofs.Step.Symmetry.Symmetry

/-! `CountCommonFamilies.Stmt`: the inputs of `CountCommonFamilies.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CountCommonFamilies.Stmt` without open inputs. -/
theorem CountCommonFamilies.proof : CountCommonFamilies.Stmt :=
  CountCommonFamilies.proof_of
    SigmaModel.FormalBox.proof
    SigmaModel.FormalSymmetry.proof
    SigmaModel.DriftTriangularDecay.proof

end SigmaModel
