module

public import SigmaModel.Proofs.Cal.HistoryMGF.Main
public import SigmaModel.Proofs.Cal.PinnedKernel.Proof
public import SigmaModel.Proofs.Cal.PinnedOneSite.Main
public import SigmaModel.Proofs.Cal.ReverseMGF.Main
public import SigmaModel.Proofs.Cal.SamplingLaw.Proof

/-! `CalReverseMGF.Stmt`: the inputs of `CalReverseMGF.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalReverseMGF.Stmt` without open inputs. -/
theorem CalReverseMGF.proof : CalReverseMGF.Stmt :=
  CalReverseMGF.proof_of
    SigmaModel.CalHistoryMGF.proof
    SigmaModel.CalPinnedOneSite.proof
    SigmaModel.CalPinnedKernel.proof
    SigmaModel.CalSamplingLaw.proof

end SigmaModel
