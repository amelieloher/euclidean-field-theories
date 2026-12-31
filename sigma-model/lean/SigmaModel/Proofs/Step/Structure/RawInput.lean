module

public import SigmaModel.Proofs.Step.RawStructure.Proof
public import SigmaModel.Proofs.Exp.Agreement.Proof
public import SigmaModel.Proofs.Exp.OutputSymmetry.Proof
public import SigmaModel.Proofs.Exp.TorusWeights.Proof
public import SigmaModel.Proofs.Exp.Translation.Proof
public import SigmaModel.Proofs.Exp.SquareSymmetry.Proof

/-! Closed raw structure input for the restoration (L1752, L2097–L2114). -/

public section

namespace SigmaModel.StepRestoration

theorem raw_structure : RawStructure.Stmt :=
  RawStructure.proof_of (OutputAgrees.proof_of TorusSelectionIntegral.proof)
    (OutputSymmetry.proof_of WeightTranslation.proof WeightSquareSymmetry.proof)

end SigmaModel.StepRestoration
