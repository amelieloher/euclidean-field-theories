module

public import SigmaModel.Proofs.Gap.Assembled.GapCutEntropy
public import SigmaModel.Proofs.Gap.CutFamily.Proof
public import SigmaModel.Proofs.Gap.StripEntropy.Proof

/-! `GapCutEntropy.Stmt`: the inputs of `GapCutEntropy.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapCutEntropy.Stmt` without open inputs. -/
theorem GapCutEntropy.proof : GapCutEntropy.Stmt :=
  GapCutEntropy.proof_of
    SigmaModel.GapStripEntropy.proof
    SigmaModel.GapCutFamily.proof

end SigmaModel
