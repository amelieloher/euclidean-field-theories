module

public import SigmaModel.Proofs.Cal.Assembled.CalEntropyReverse
public import SigmaModel.Proofs.Cal.MGFPinsker.Main
public import SigmaModel.Proofs.Cal.ReverseMGF.Closed.CalReverseMGF
public import SigmaModel.Proofs.Cal.SamplingLaw.Proof

/-! `CalEntropyReverse.Stmt`: the inputs of `CalEntropyReverse.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalEntropyReverse.Stmt` without open inputs. -/
theorem CalEntropyReverse.proof : CalEntropyReverse.Stmt :=
  CalEntropyReverse.proof_of
    SigmaModel.CalSamplingLaw.proof
    SigmaModel.CalReverseMGF.proof
    SigmaModel.CalMGFPinsker.proof

end SigmaModel
