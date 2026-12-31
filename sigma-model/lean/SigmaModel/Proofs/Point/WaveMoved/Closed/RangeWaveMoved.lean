module

public import SigmaModel.Proofs.FormCalc.Partial.Fibre
public import SigmaModel.Proofs.Point.WaveMoved.Proof

/-! `RangeWaveMoved.Stmt`: the inputs of `RangeWaveMoved.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RangeWaveMoved.Stmt` without open inputs. -/
theorem RangeWaveMoved.proof : RangeWaveMoved.Stmt :=
  RangeWaveMoved.proof_of
    SigmaModel.FormCalc.PartialGraphClosed.proof

end SigmaModel
