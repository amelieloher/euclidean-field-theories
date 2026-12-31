module

public import SigmaModel.Proofs.Del.Assembled.DelProductBalls
public import SigmaModel.Proofs.Del.SliceBalls.Proof
public import SigmaModel.Proofs.Del.SliceReduction.Proof

/-! `DelProductBalls.Stmt`: the inputs of `DelProductBalls.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `DelProductBalls.Stmt` without open inputs. -/
theorem DelProductBalls.proof : DelProductBalls.Stmt :=
  DelProductBalls.proof_of
    SigmaModel.DelSliceReduction.proof
    SigmaModel.DelSliceBalls.proof

end SigmaModel
