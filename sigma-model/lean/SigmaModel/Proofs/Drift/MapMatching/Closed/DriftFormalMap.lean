module

public import SigmaModel.Proofs.Drift.FoldedJets.Proof
public import SigmaModel.Proofs.Drift.MapMatching.FormalMap
public import SigmaModel.Proofs.Drift.TorusMatch.Proof

/-! `DriftFormalMap.Stmt`: the inputs of `DriftFormalMap.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `DriftFormalMap.Stmt` without open inputs. -/
theorem DriftFormalMap.proof : DriftFormalMap.Stmt :=
  DriftFormalMap.proof_of
    SigmaModel.DriftFormalFoldedJets.proof
    SigmaModel.DriftFormalTorusMatch.proof

end SigmaModel
