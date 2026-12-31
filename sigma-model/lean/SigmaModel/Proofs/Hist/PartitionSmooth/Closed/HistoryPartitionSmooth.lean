module

public import SigmaModel.Proofs.Hist.InverseSupport.Main
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.PartitionSmooth.Proof

/-! `HistoryPartitionSmooth.Stmt`: the inputs of `HistoryPartitionSmooth.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `HistoryPartitionSmooth.Stmt` without open inputs. -/
theorem HistoryPartitionSmooth.proof : HistoryPartitionSmooth.Stmt :=
  HistoryPartitionSmooth.proof_of
    SigmaModel.HistoryInverseSupport.proof
    SigmaModel.HistoryNormalisation.proof

end SigmaModel
