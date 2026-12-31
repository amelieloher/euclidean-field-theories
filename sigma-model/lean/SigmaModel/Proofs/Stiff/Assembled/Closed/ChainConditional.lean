module

public import SigmaModel.Proofs.Hist.Log.Closed.HistoryLogAgreement
public import SigmaModel.Proofs.Hist.Log.Closed.HistoryLogDecay
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.PartitionSmooth.Closed.HistoryPartitionSmooth
public import SigmaModel.Proofs.Hist.Rotation.Proof
public import SigmaModel.Proofs.Stiff.Assembled.ChainConditional

/-! `ChainConditional.Stmt`: the inputs of `ChainConditional.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ChainConditional.Stmt` without open inputs. -/
theorem ChainConditional.proof : ChainConditional.Stmt :=
  ChainConditional.proof_of
    SigmaModel.HistoryLogDecay.proof
    SigmaModel.HistoryLogAgreement.proof
    SigmaModel.HistoryNormalisation.proof
    SigmaModel.HistoryPartitionSmooth.proof
    SigmaModel.HistoryRotation.proof

end SigmaModel
