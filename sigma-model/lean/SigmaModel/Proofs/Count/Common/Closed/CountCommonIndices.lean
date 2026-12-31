module

public import SigmaModel.Proofs.Count.Common.Indices
public import SigmaModel.Proofs.Count.RunGeometry.Main

/-! `CountCommonIndices.Stmt`: the inputs of `CountCommonIndices.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CountCommonIndices.Stmt` without open inputs. -/
theorem CountCommonIndices.proof : CountCommonIndices.Stmt :=
  CountCommonIndices.proof_of
    SigmaModel.CountRunGeometry.proof

end SigmaModel
