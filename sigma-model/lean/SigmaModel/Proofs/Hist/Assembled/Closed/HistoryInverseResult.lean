module

public import SigmaModel.Proofs.Hist.Assembled.HistoryInverseResult
public import SigmaModel.Proofs.Hist.InverseEnergy.Proof
public import SigmaModel.Proofs.Hist.InverseExists.Closed.HistoryInverseExists
public import SigmaModel.Proofs.Hist.ScoreCovariance.Covariance

/-! `HistoryInverseResult.Stmt`: the inputs of `HistoryInverseResult.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `HistoryInverseResult.Stmt` without open inputs. -/
theorem HistoryInverseResult.proof : HistoryInverseResult.Stmt :=
  HistoryInverseResult.proof_of
    SigmaModel.HistoryInverseExists.proof
    SigmaModel.HistoryInverseEnergy.proof
    SigmaModel.HistoryScoreCovariance.proof

end SigmaModel
